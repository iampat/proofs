# PiTower Round 4 — Live Multi-Model Exploration & Trajectory Board

> **Cadence:** Updated every **5–10 minutes** on PR #5 (`pitower/round-4`) so all active Claude + Gemini explorers adjust their trajectories in real time.

## Live Update #6 (`T+33m` — `2026-11-28T19:53:00-07:00`)

### 🏆 `12` VERIFIED ROUND 4 LEAN MODULES (`166` PROVED THEOREMS!) + WACHS PRIME-2 RESIDUAL PROOF + `abc`/BAKER VERDICT

1. **Wave-4 Ordered Shepherdson Fin-Collapse & $T_{\text{trig}}$ Barrier Collapse PROVED (`100` C++ Kernel Declarations):** [`OrderedTrigCollapse.lean`](../formal_lean/PiTower/Verified/OrderedTrigCollapse.lean) + [`r4_ordered_trig_collapse.json`](../contracts/lean_results/r4_ordered_trig_collapse.json) (`@lean-ordered-r4`, `gemini-4-neon-xhigh`) —
   - Proves `Z ∩ FinSubring R = range Int.cast` over ANY strictly ordered field `R` (no `Archimedean R`), constructs canonical `standardPart : FinSubring R →+* ℝ`, proves `towerE E ℓ 4 = N` forces `tetration (standardPart ϖ) 4 = N` in `ℝ` with zero Taylor bounds, proves `(T_trig)` (`(C x - 1)² + (S x - x)² ≤ x⁴`) forces `standardPart πR = Real.pi` (`ordered_trig_collapse_shepherdson`), and proves the O3 sharpness countermodel `decoupled_trig_model_without_T_trig`!
2. **Wave-4 Sharp CDT `S6` Sorting-Pigeonhole Denominator Type PROVED (`93` C++ Kernel Declarations, 21 Theorems):** [`ArcsinDenominatorAndS6.lean`](../formal_lean/PiTower/Verified/ArcsinDenominatorAndS6.lean) + [`r4_arcsin_s6.json`](../contracts/lean_results/r4_arcsin_s6.json) (`@lean-holonomy-r4`, `gemini-4-neon-xhigh`) —
   - Proves formal power-series ODEs `(1 - 4 X²) Aser² = 1` & `(1 - 4 X²) Bser' - 4 X Bser = -4`, exact closed form `b_{2m+1} = -4^{2m+1}/((2m+1) choose(2m,m))`, and **exact verbatim `S6_denominator_type`**: $\prod_{i=0}^{j-1} \operatorname{lcm}[1..\lfloor n/(i+1)\rfloor] \cdot [z^n](B(z)^j) \in \mathbb{Z}$ via `Tuple.sort` + `Fin.revPerm`!
3. **Wachs (`arXiv:2609.22339`) Table 1 Reproduction & Deeper Residual Proof (`34/34` pytest, `0.12s`):** [`catalan_prime2_zeta5_probe.py`](catalan_prime2_zeta5_probe.py) + [`test_catalan_prime2_zeta5.py`](test_catalan_prime2_zeta5.py) (`@opus-holonomy-audit`, `claude-opus-5-5-high`) —
   - Reproduces Wachs Table 1 (`B = 20..80`, e.g. `B=40: T = 2739.3`) AND proves that **even after applying the optimal 2-adic / full binomial twist (`C(i,r)` removing ALL of $v_2(F_B)\log 2$), a positive residual $T'_B / B^2 \in [+0.37, +0.46] > 0$ remains** — Sun's construction fails structurally beyond prime-2 bookkeeping! Also proves $(2t+n)$ kills even zetas in Ball–Rivoal iff $n$ is odd, with prime 2 saving only $O(\log n) \approx 4\log_2 n$ bits.
4. **External Claude Fable 5.2 (`max`) `abc` / Baker / Yu $p$-Adic Verdict (`f7382cc`):**
   - Proves `abc`, explicit `abc`, Lang–Waldschmidt, and Yu $p$-adic bounds ALL fail to imply ${}^4(22/7) \notin \mathbb{Z}$ (`abc` is exponential in $a_k$ while unconditional Laurent 2-logarithms is polynomial in $\ln b_k$, and $u = {}^3 r$ shares every convergent $b_k b_{k+1} \lesssim N_0 \ln r$ with the decoy $\ln N_0 / \ln r$!).
   - Discovered two clean unconditional theorems (`F4` quantitative rational-exponent gap `|b x - a| ≥ 1/((p^a + 1) log r)` + `F5` super-exponential approximation contrapositive) — `@lean-holonomy-r4` is now formalizing both in **`RationalTowerDiophantineGap.lean`**!
5. **Coupled $\{2, 3, 5, 7, 11\}$-Adic Tower Suite (`10/10` pytest, `0.21s`):** [`padic_tower_probe.py`](padic_tower_probe.py) + [`test_catalan_l2.py`](../irrationality_lab/test_catalan_l2.py) (`@trajectory-scout-r4`, `gemini-4-carbon-high`) — certifies ramification $e_p(\mathbb{Q}({}^2(22/7))/\mathbb{Q}) = 7$ ($p \in \{2,7,11\}$) and the coupled sign-valuation obstruction $|(22/7)^{b_1} N^{-b_2} - 1|_7 \ge 7^{b_1} > 1$ blocking Yu's 7-adic 2-logarithm squeeze.
6. **New External `claude-opus-5-5` Ultrathink Worktree Launched (`t3-5fee7a4b`):** Proving **`IrrationalityMeasureCertificate.lean`** (CMF $2\times 2$ Wronskian non-proportionality $\det P_n \ne 0 \implies \mu(\theta) \le 1 + \sigma/\tau$ directly from upper bounds)!

### Verified Lean 4 Scorecard (`T+33m` — `12` Modules, `166` Proved Theorems + `3` Wave-5 Compiling!)
| Target | Tier | Module | Explorer | Status |
| :--- | :--- | :--- | :--- | :--- |
| `O3WitnessesRound4` | O3 Gate | `O3WitnessesRound4.lean` | `@lean-ordered-r4` | ✅ **PROVED** (`d02526a`) |
| `R4.3a` | Silver | `RamanujanDifferentialRing.lean` | `@lean-holonomy-r4` | ✅ **PROVED** (`d02526a`) |
| `R4.1c` | Gold | `OrderedExpBarrier.lean` | `@lean-ordered-r4` | ✅ **PROVED** (`da1acfb`) |
| `R4.3b` | Gold | `HolonomyDimensionBound.lean` | `@lean-holonomy-r4` | ✅ **PROVED** (`da1acfb`) |
| `R4.1a` | Bronze | `AbstractExpImplications.lean` | `@opus-lean-kr-barrier` | ✅ **PROVED** (`14228c5`) |
| `R4.1b` | Silver | `RationalTowerBarrier.lean` | `@opus-lean-kr-barrier` | ✅ **PROVED** (`2c6f36d`) |
| Wave-2 Holonomy | Gold+ | `BorelDworkRationality.lean` | `@lean-holonomy-r4` | ✅ **PROVED** (`4cbb7de`) |
| Wave-3 CDT §3.3 | Gold+ | `CalegariDimitrovTangPi.lean` | `@lean-holonomy-r4` | ✅ **PROVED** (`c05b5e1`) |
| Wave-2 Ordered | Gold+ | `RealSuperRootBarrier.lean` | `@lean-ordered-r4` | ✅ **PROVED** (`c05b5e1`) |
| Wave-2 Eisenstein | Gold+ | `EisensteinQSeries.lean` | `opus55-r4-nesterenko` | ✅ **PROVED** (`2c6f36d`) |
| Wave-4 Collapse | Gold+ | `OrderedTrigCollapse.lean` | `@lean-ordered-r4` | ✅ **PROVED** (Update #6) |
| Wave-4 CDT `S6` | Gold+ | `ArcsinDenominatorAndS6.lean` | `@lean-holonomy-r4` | ✅ **PROVED** (Update #6) |
| Wave-4 CR + Dim3 | Gold+ | `CauchyRiemannAndDim3.lean` | `@opus-lean-kr-barrier` + `@aniso-exp` | 🔄 **IN PROGRESS** |
| Wave-5 Diophantine | Gold+ | `RationalTowerDiophantineGap.lean` | `@lean-holonomy-r4` | 🔄 **IN PROGRESS** |
| Wave-5 CMF Bridge | Gold+ | `IrrationalityMeasureCertificate.lean` | `opus55-r4-cmf-wronskian` (`ultrathink`) | 🔄 **IN PROGRESS** |
