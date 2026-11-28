# PiTower Round 2 Proposal: Advancing the Mathematical & Formal Frontier for ${}^4\pi = \pi^{\pi^{\pi^\pi}}$

**Repository:** `github.com/iampat/proofs` (`pitower/`)  
**Baseline Commit:** `4797e52` (Round 1 complete: 58 Lean 4 theorems, 0 `sorry`, 32/32 Python tests, 22 red-team audits, 9 mapped obstructions)  
**Target Problem:** Determine whether the fourth tetration of $\pi$ (${}^4\pi = \pi^{\pi^{\pi^\pi}}$, evaluated top-down / right-associatively) belongs to $\mathbb{Z}$, and push both the **unconditional formal frontier** and the **minimal conditional / obstruction frontier** decisively beyond Round 1.

---

## 1. Honest Diagnosis of Round 1 (Why We Need a More Ambitious Round 2)

Round 1 built a clean, kernel-verified neuro-symbolic pipeline and proved 58 theorems in Lean 4 + Mathlib (`v4.36.0`) with zero `sorry`, zero custom `axiom`, and only standard axioms `[propext, Classical.choice, Quot.sound]`. However, a rigorous audit reveals **five structural ceilings** that kept Round 1 on the outer perimeter of the problem:

1. **Numerical closures live only in Python, not Lean 4:**  
   Round 1 certified $36 < {}^2\pi < 37$, $1340164183006357435 < {}^3\pi < 1340164183006357436$, and the exact $666{,}262{,}452{,}970{,}848{,}504$-digit window of ${}^4\pi$ only via 500-dps `mpmath.iv` in [`redteam_filter/prove_tet3_nonint.py`](redteam_filter/prove_tet3_nonint.py). Inside Lean 4 ([`ConditionalReductions.lean`](formal_lean/PiTower/Verified/ConditionalReductions.lean)), we only proved $3^{3^{27}} < {}^4\pi$ ($\sim 10^{3.6 \times 10^{12}}$, five orders of magnitude below the true log-height) and did **not** yet prove ${}^2\pi \notin \mathbb{Z}$ or ${}^3\pi \notin \mathbb{Z}$ inside Lean.
2. **Conditional reductions are stronger than mathematically necessary:**  
   Look closely at `algIndep_tet3_and_step5_implies_not_int_tet4` in [`ConditionalReductions.lean`](formal_lean/PiTower/Verified/ConditionalReductions.lean): it assumes full multivariate `AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]`, yet the proof *only ever evaluates a degree-1 linear polynomial* (`LinearIndependent ℚ ![1, π, ²π, ³π]`). Likewise, our fake-$\pi$ transcendence separation theorem (`gelfondSchneider_implies_exists_transcendental_tet2_eq_two`) still takes `GelfondSchneiderProp` as an unproved `Prop` hypothesis instead of proving Gelfond–Schneider unconditionally.
3. **Obstructions are logged empirically, not proved as formal meta-theorems:**  
   Our 9 entries in [`curriculum_memory/obstruction_log.jsonl`](curriculum_memory/obstruction_log.jsonl) document real barriers (Cauchy vs. Siegel growth, Four/Six Exponentials vacuum, sublinear continued-fraction precision threshold, fake-$\pi$ decoy survival), but none of these structural impossibility / sharpness results are yet machine-checked theorems in Lean 4.
4. **Evolutionary search was parameter-bound, not open-ended program synthesis:**  
   [`witness_search/tracks.py`](witness_search/tracks.py) mutated numeric hyperparameters inside hand-coded families (`TrackAGenome`, `TrackBGenome`, `TrackCGenome`). It could not invent genuinely new auxiliary functions, differential/Mahler operators, exponential matrices, or modular identities.
5. **Untapped analytic identities of $\pi$ and deep Diophantine computation:**  
   Round 1 relied almost exclusively on $e^{i\pi} + 1 = 0$ and shallow continued fractions (`cf_depth <= 24`). It did not exploit **odd-multiple period decoys** $(2k+1)\pi$ (which satisfy $e^{i\alpha} = -1$ too!), deep 10,000–50,000-digit Diophantine / PSLQ probes on ${}^3\pi$ and $\ln \pi$, unconditional transcendence measures of $\pi$, or **Nesterenko's theorem** ($\operatorname{trdeg}_{\mathbb{Q}} \mathbb{Q}(\pi, e^\pi, \Gamma(1/4)) = 3$) via Ramanujan/Eisenstein modular series.

---

## 2. Strategic Premise for Round 2

An unconditional proof of ${}^4\pi \notin \mathbb{Z}$ is one of the hardest open problems in transcendental number theory; claiming a shortcut without solving a Schanuel-scale barrier would almost certainly smuggle in a hidden flaw. Therefore, Round 2 adopts a **dual-mandate research strategy**:

1. **Guarantee permanent, publishable mathematical progress** by closing the unconditional Lean 4 gaps (formal ${}^2\pi, {}^3\pi \notin \mathbb{Z}$, full Hermite–Lindemann + Gelfond–Schneider, minimal conditional hypothesis lattice, and formal sharpness/impossibility theorems for classical proof methods).
2. **Maximize genuine discovery surface** by upgrading the search engine to **sandboxed open-ended symbolic-program synthesis** backed by an adversarial red-team gate, deep 50,000-digit Diophantine computation, and systematic exploration of non-classical $\pi$-identities (Nesterenko modular algebras, elliptic periods, and effective transcendence measures).

---

## 3. The Five Frontier Tracks (Rungs 5–8)

### Track I (Rung 5 — High Certainty): Complete Unconditional Closure in Lean 4

Goal: Upgrade `formal_lean/PiTower/Verified/` from foundational scaffolding into a self-contained, zero-`sorry`, zero-`native_decide` transcendental-number-theory library covering all tractable unconditional targets on the $\pi$-tower.

1. **Verified Dyadic / Taylor Interval Arithmetic Engine (`PiTower/Verified/IntervalBounds.lean` & `PiTower/Verified/Tet2Tet3NonInt.lean`)**
   - Build clean, kernel-checked rational/dyadic enclosure lemmas for `Real.log` (via `Real.log_one_sub` / `atanh` / power series with rigorous remainder) and `Real.exp` (via `Real.sum_le_exp_of_nonneg` and `Real.exp_bound`), paired with Mathlib's `Real.pi_gt_d6` / `Real.pi_lt_d6` (or higher-precision verified Machin-formula enclosures for `Real.pi` if needed for ${}^3\pi$).
   - **Milestone I.1 (Mandatory):** Machine-verify unconditionally in Lean 4:
     ```lean
     theorem tet2_pi_bounds : (36 : ℝ) < tetration Real.pi 2 ∧ tetration Real.pi 2 < 37
     theorem tet2_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 2 = (N : ℝ)
     ```
   - **Milestone I.2 (Ambitious Stretch):** Using a verified Machin-type enclosure of $\pi$ to $\ge 25$ decimal digits (proving `3.1415926535897932384626433 < Real.pi < ...` via `Real.arctan` Taylor series in Lean 4) plus verified `log`/`exp` scaling, machine-verify:
     ```lean
     theorem tet3_pi_bounds :
       (1340164183006357435 : ℝ) < tetration Real.pi 3 ∧
       tetration Real.pi 3 < (1340164183006357436 : ℝ)
     theorem tet3_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 3 = (N : ℝ)
     theorem tet4_pi_exact_digit_bounds (N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) :
       (1340164183006357435 : ℝ) * Real.log Real.pi < Real.log (N : ℝ) ∧
       Real.log (N : ℝ) < (1340164183006357436 : ℝ) * Real.log Real.pi
     ```
     This eliminates the Python-vs-Lean verification gap on Rung 1 and upgrades the Lean height bound on any hypothetical integer $N = {}^4\pi$ from $10^{3.6 \times 10^{12}}$ to the exact $6.6626 \times 10^{17}$-digit enclosure.

2. **Full Hermite–Lindemann & Unconditional Gelfond–Schneider (`PiTower/Verified/HermiteLindemann.lean` & `PiTower/Verified/GelfondSchneider.lean`)**
   - Extract and generalize the symmetric-polynomial + `LindemannWeierstrass.exp_polynomial_approx` machinery already verified in [`PiTranscendental.lean`](formal_lean/PiTower/Verified/PiTranscendental.lean) and [`LogTranscendence.lean`](formal_lean/PiTower/Verified/LogTranscendence.lean) to prove the general **Hermite–Lindemann theorem**:
     ```lean
     theorem transcendental_exp_of_isAlgebraic_ne_zero {α : ℂ}
         (hα : IsAlgebraic ℚ α) (hne : α ≠ 0) : Transcendental ℚ (Complex.exp α)
     ```
     and as corollaries: transcendence of $\pi$, $e$, $\ln \alpha$ for algebraic $\alpha \notin \{0,1\}$, and $\cos \alpha, \sin \alpha$ for nonzero algebraic $\alpha$.
   - **Formalize the Gelfond–Schneider Theorem** (Schneider's interpolation-determinant / Siegel-lemma + Schwarz-lemma proof, or Gelfond's derivative method):
     - Structure cleanly as modular verified lemmas in `PiTower/Verified/` (Siegel's lemma over $\mathcal{O}_K$ / $\mathbb{Z}$, Liouville height lower bound for algebraic numbers, Schwarz lemma / maximum modulus upper bound on $\mathbb{C}$, non-vanishing / multiplicity zero estimate) while keeping any unfinished assembly step strictly in `PiTower/Staging/` until 100% discharged.
     - Once proved, discharge `GelfondSchneiderProp` in [`ConditionalReductions.lean`](formal_lean/PiTower/Verified/ConditionalReductions.lean), turning **`exists_transcendental_tet2_eq_two : ∃ T : ℝ, 1 < T ∧ Transcendental ℚ T ∧ tetration T 2 = 2`** into a **100% unconditional Lean 4 theorem**!

---

### Track II (Rung 6 — Frontier Mathematics): Minimal Hypothesis Lattice & Formal Sharpness / Impossibility Theorems

Goal: Push the logical boundary between *unconditionally known* and *conditionally sufficient* as tightly as possible, and machine-check *why* weaker classical hypotheses fail.

1. **Tightening the Conditional Frontier (`PiTower/Verified/MinimalHypotheses.lean`)**
   - **Downgrade #1 — Linear vs. Algebraic Independence:**  
     Prove strictly weaker than Round 1's `algIndep_tet3_and_step5_implies_not_int_tet4`:
     ```lean
     theorem linIndep_tet3_and_step5_implies_transcendental_tet4
         (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3])
         (hS4 : SchanuelAtPiTower 4) :
         Transcendental ℚ (tetration Real.pi 4)
     ```
     and prove `AlgebraicIndependent ℚ ![π, ²π, ³π] → LinearIndependent ℚ ![1, π, ²π, ³π]` to formalize the strict logical hierarchy!
   - **Downgrade #2 — 2-Element Relative Transcendence Collapse (`π` and `${}^5\pi$`)**:  
     Prove unconditionally:
     - `tet4_not_int_of_tet5_not_mem_poly_pi`: if ${}^5\pi \notin \mathbb{Q}[\pi]$ (`Subalgebra.adjoin ℚ {Real.pi}`), then ${}^4\pi \notin \mathbb{Z}$.
     - `tet4_not_rat_of_algIndep_pi_tet5`: `AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 5] → ¬ ∃ q : ℚ, tetration Real.pi 4 = q`.
   - **Downgrade #3 — Low-Dimensional (2-Tuple & 3-Tuple) Schanuel Consequences**:  
     Prove unconditionally that under ${}^4\pi = N \in \mathbb{Z}$, the 3-tuple `![Complex.I * Real.pi, Real.log Real.pi, tetration Real.pi 3 * Real.log Real.pi]` is **unconditionally $\mathbb{Q}$-linearly independent** (using Round 1's `tet4_int_implies_irrational_tet3`!). Deduce:
     - Under **3-tuple Schanuel alone** (`SchanuelAt3`), if ${}^4\pi = N \in \mathbb{Z}$, then `AlgebraicIndependent ℚ ![Real.pi, Real.log Real.pi, tetration Real.pi 3]` — hence *any* single algebraic relation among $\{\pi, \ln \pi, {}^3\pi\}$ contradicts ${}^4\pi \in \mathbb{Z}$.
     - Under **2-tuple Schanuel alone** on `![i*pi, log N]`, if ${}^4\pi = N \in \mathbb{Z}$, then `AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 3 * Real.log Real.pi]`.
   - **Downgrade #4 — Effective Linear-Form-in-Logs & Irrationality-Measure Reductions**:  
     Formalize explicit Diophantine-measure hypotheses (e.g., an effective Baker–Mahler lower bound $|q \ln N - p \ln \pi| \ge c \cdot \exp(-C \cdot (\ln N)^\alpha (\ln q)^\beta)$) and derive the exact threshold on $(\alpha, \beta, C)$ vs. empirical continued-fraction partial quotients $a_{k+1}$ of ${}^3\pi$ that would force ${}^4\pi \neq N$.
   - **Downgrade #5 — Euler-Period Integrality Characterizations**:  
     Formalize exact equivalences linking ${}^4\pi \in \mathbb{Z}$ to $\exp(2\pi i \cdot {}^4\pi) = 1$, $\sin(\pi \cdot {}^4\pi) = 0$, and $\cos(\pi \cdot {}^4\pi) \in \{-1, 1\}$, plus prime-power splitting (`tet4_pi_eq_pow_iff`: ${}^4\pi = m^k \iff ({}^3\pi / k) \ln \pi = \ln m$).

2. **Formal Obstruction & Sharpness Meta-Theorems (`PiTower/Verified/ObstructionTheory.lean`)**
   - **Dense Fourth-Super-Root Decoy Barrier (Unconditional in Lean 4):**  
     Prove unconditionally:
     ```lean
     theorem dense_fourth_super_roots_near_pi :
         ∀ ε : ℝ, 0 < ε → ∃ (t : ℝ) (N : ℤ),
           1 < t ∧ |t - Real.pi| < ε ∧ tetration t 4 = (N : ℝ)
     ```
     *Mathematical significance:* Since `tetration · 4` is continuous and strictly increasing with derivative $\sim {}^4\pi \cdot {}^3\pi \cdot {}^2\pi \cdot \pi \cdot (\ln \pi)^3 \gg 10^{10^{17}}$ at $\pi$, every $\varepsilon$-neighborhood of $\pi$ contains infinitely many real fourth super-roots $t_N$ with ${}^4(t_N) = N \in \mathbb{Z}$! Machine-checking this proves formally that **no proof relying solely on finite-precision approximation of $\pi$** (with error $\ge 10^{-10^{17}}$) can ever resolve ${}^4\pi \notin \mathbb{Z}$.
   - **Sharpness of Schanuel Dimension 5 (Unconditional Rank-Gap Theorem):**  
     Prove formally that on the $\pi$-tower under ${}^4\pi = N \in \mathbb{Z}$, the Schanuel generator-count minus exponent-count is $0$ for dimensions $k \in \{1, 2, 3\}$ (no contradiction possible from trdeg counting alone) and becomes $-1$ for the first time at $k = 4$ (5 exponents, 4 generators).
   - **Exponential-Matrix Vacuum Lemma:**  
     Formally define `FourExponentialsConjecture` and `SixExponentialsTheorem` (explicit `Prop`s) and prove that on any exponential matrix containing the entry $\ln \pi$, their existential transcendence conclusion is **trivially satisfied** by `transcendental_pi` without constraining ${}^4\pi$—formally explaining our Round 1 Track B rank-deficit obstructions and proving that matrix methods must either eliminate $\ln \pi$ or step up to **algebraic-independence (trdeg $\ge 2$)** conclusions (Waldschmidt's Subgroup Conjecture / Roy's Strong Algebraic Independence).

---

### Track III (Rung 7 — System Architecture Leap): True Open-Ended AlphaEvolve Synthesis & Hardened Red-Team Sandbox

Goal: Break out of fixed parameter templates so the swarm can propose, execute, falsify, and formally stage **genuinely new symbolic proof ideas**.

1. **AST / Code-Level Witness Synthesis (`witness_search/ast_synthesizer.py` & `witness_search/program_pool.py`)**
   - Move from mutating numeric fields to maintaining an **island-based MAP-Elites archive** (indexed by `(track, hypothesis_strength, pi_identity_type)`) of **executable Python/SymPy proof-kernel programs**.
   - Each evolved program specifies:
     1. A symbolic construction (`SymPy` auxiliary function $F(z)$, differential operator, exponential matrix, integral kernel, or modular relation) explicitly parameterized by a free base symbol `x` (never hardcoded to `sp.pi` so decoys can be substituted cleanly!);
     2. An explicit analytic $\pi$-identity residual $R(x)$ vanishing at $x = \pi$;
     3. A symbolic/interval upper-bound generator and integrality/non-vanishing lower-bound generator (returning `margin` + auditable `InequalityCheckSpec`s);
     4. An optional Lean 4 statement template for automatic staging.
   - Mutations combine **LLM-guided mathematical rewrites** (prompted with synthesized negative constraints from `obstruction_log.jsonl`) and **deterministic structural mutations** (changing integral kernels, adding Euler-period factors, permuting exponential-matrix rows/columns, varying Padé–Hermite shift weights).

2. **Hardened Subprocess Red-Team Gate (`redteam_filter/sandbox_gate.py` & upgraded `decoy_bases.py`)**
   - Execute synthesized candidate programs in a strict **resource-bounded isolated subprocess** (`< 5s` wall time, restricted imports: `mpmath`, `sympy`, `numpy`, `math`).
   - **Upgraded Fake-$\pi$ Decoy Suite (18+ decoys across 6 families):**
     1. $T$ solving $T^T = 2$ (transcendental by Gelfond–Schneider);
     2. Third super-roots $s_M$ ($M \in \{2, 3, 10, 100\}$);
     3. Fourth super-roots $t_N$ ($N \in \{2, 3, 10, 100, 10^6, 10^{12}\}$);
     4. Ultra-near-$\pi$ fourth super-roots $t_{2^K}$ ($|t - \pi| < 10^{-20}$ and a higher-precision variant with $|t - \pi| < 10^{-100}$);
     5. **NEW — Odd-Multiple Period Decoys** $\alpha_m = (2m + 1)\pi$ for $m \in \{1, 2, -1\}$ AND perturbed super-roots near $3\pi$: these **satisfy $e^{i\alpha} + 1 = 0$ identically** while having completely different tetration values! Any proof invoking only $e^{i\pi} + 1 = 0$ without also fixing $\pi$ as the *minimal positive half-period* ($3 < \pi < 4$) or using an identity unique to $\pi$ is caught as `REJECTED_AMBIGUOUS_PERIOD_BRANCH`!
     6. **NEW — Algebraic/Liouville Base Decoys** ($\sqrt{2}$, $e$, $\pi + 10^{-500}$) to test sensitivity of interval/transcendence claims at **2,000-digit `mpmath.iv` precision** (upgraded from 500 dps for deep CF and PSLQ candidates).

3. **Automated Staging Bridge (`formal_lean/PiTower/Staging/`)**
   - Every Rung 7 synthesized candidate that passes `sandbox_gate.py` with `margin < 0` and represents a novel symbolic reduction is emitted to `contracts/candidates/` with an auto-generated Lean 4 staging skeleton in `PiTower/Staging/` for `@lean-transcendence` to prove or formally classify as `LEAN_BLOCKED` (feeding precise Lean tactic/mathematical obstructions back into `obstruction_log.jsonl`).

---

### Track IV (Rung 7 — Empirical Discovery): Deep 50,000-Digit Diophantine & PSLQ Laboratory

Goal: Build a dedicated high-precision computational lab (`diophantine_lab/`) to extract sharp quantitative data about ${}^2\pi$, ${}^3\pi$, and $\ln \pi$ that directly feeds Track II and Track III.

1. **Deep Continued-Fraction Scan (`diophantine_lab/cf_scanner.py`)**
   - Compute ${}^2\pi$, ${}^3\pi$, $\ln \pi$, and ${}^3\pi \ln \pi$ to **10,000–50,000 decimal digits** (using `mpmath` with optional `gmpy2` acceleration if available) and extract the first **10,000+ partial quotients** of ${}^3\pi$ and $\ln \pi$.
   - Record:
     - Empirical **Khinchin geometric mean** and **Lévy constant** diagnostics (testing whether ${}^3\pi$ behaves like a typical real number or exhibits anomalous Diophantine spikes);
     - Top record partial quotients $a_{k+1}$ and sharpest verified convergents $p_k / q_k$ of ${}^3\pi$, producing tightest unconditional conditional-linear-form inequalities $|q_k \ln N - p_k \ln \pi| < \frac{\ln \pi}{q_{k+1}}$ pluggable directly into `linear_form_logs_excludes_tet4_int`;
     - Exact finite-denominator exclusion radius $Q_{\max}$ proving ${}^3\pi \neq p/q$ for all $1 \le q \le Q_{\max}$ (far stronger quantitatively than just $q = 1$).
2. **High-Dimension PSLQ / LLL Algebraic-Relation Exclusion (`diophantine_lab/pslq_bounds.py`)**
   - Run 2,000-digit PSLQ/LLL searches testing:
     - Linear relations among $\{1, \pi, {}^2\pi, {}^3\pi\}$ (directly probing Round 2's weakened hypothesis `LinearIndependent ℚ ![1, π, ²π, ³π]`!);
     - Linear relations among $\{1, \pi, \ln \pi, {}^2\pi, {}^3\pi, e^\pi, \Gamma(1/4)\}$ (testing whether ${}^2\pi$ or ${}^3\pi$ sits near any low-height combination of Nesterenko's algebraically independent constants!);
     - Low-degree polynomial relations $P(\pi, {}^2\pi, {}^3\pi) = 0$ up to total degree 4–6.
   - Output certified **LLL/PSLQ norm lower bounds** (e.g., "no integer linear relation among $\{1, \pi, {}^2\pi, {}^3\pi\}$ exists with Euclidean norm $< 10^{300}$").
3. **Prime-Power & Modular-Log Diagnostics (`diophantine_lab/modular_probes.py`)**
   - For small exponents $k \in \{2, \dots, 64\}$, analyze ${}^3\pi / k$ convergents under $N = m^k$ and test whether any congruence/modular-log structure yields tighter exclusions than the base case $k = 1$.

---

### Track V (Rung 8 — Moonshot Open Discovery): Beyond $e^{i\pi} = -1$ — Nesterenko Modular Algebras, Elliptic Periods & Non-Classical Auxiliary Functions

Goal: Conduct bounded, disciplined moonshot exploration into **genuinely non-trivial $\pi$-identities** that go beyond Euler's $e^{i\pi} = -1$:

1. **Nesterenko's Theorem Bridge ($\{\pi, e^\pi, \Gamma(1/4)\}$):**
   - Nesterenko (1996) proved unconditionally that $\pi$, $e^\pi$, and $\Gamma(1/4)$ are algebraically independent over $\mathbb{Q}$ using the differential algebra of Ramanujan's Eisenstein series $(E_2, E_4, E_6)$ evaluated at $q = e^{-2\pi}$.
   - Investigate whether any identity rewriting $\pi^z = (e^{\pi})^{z \ln(\pi)/\pi}$ or combining $q = e^{-2\pi}$ with the counter-assumption $e^{{}^3\pi \ln \pi} = N \in \mathbb{Z}$ yields either:
     - A **new conditional reduction** from a Nesterenko-type / Mahler-type modular independence hypothesis (weakening Schanuel in an *orthogonal* direction!), OR
     - A **sharply characterized modular obstruction** explaining exactly why $\ln \pi$ decouples the $\pi$-tower from $q = e^{-2\pi}$ modular orbits.
2. **Elliptic / Gamma / Hypergeometric Identities of $\pi$:**
   - Probe $\Gamma(1/2)^2 = \pi$, Gauss's AGM / complete elliptic integral $K(1/\sqrt{2}) = \frac{\Gamma(1/4)^2}{4\sqrt{\pi}}$, and Chudnovsky/Beukers/Salikhov-style Padé–Legendre integral kernels via Track III's AST synthesizer.
   - Any candidate claiming a breakthrough MUST survive the hardened 18-decoy gate (including odd-multiple $(2k+1)\pi$ decoys and $10^{-100}$ super-root decoys), 2,000-dps interval audit, and Lean 4 zero-`sorry` formalization.

---

## 4. Tiered Success Criteria & Acceptance Gates

To guarantee Round 2 delivers concrete, verified scientific value regardless of whether the open problem yields:

| Tier | Milestone Criteria |
|---|---|
| **Bronze (Minimum Floor)** | Lean 4 unconditional `tet2_pi_not_int` ($36 < {}^2\pi < 37$), full Hermite–Lindemann theorem, `LinearIndependent ℚ ![1, π, ²π, ³π] + SchanuelAtPiTower 4` downgrade, 2-element $(\pi, {}^5\pi)$ reduction, formal `dense_fourth_super_roots_near_pi` + Schanuel-dim-5 sharpness meta-theorems, hardened 18-decoy gate (with $(2k+1)\pi$), 10k-digit CF/PSLQ lab, and GitHub Actions CI. |
| **Silver (Primary Target)** | Everything in Bronze **+** Lean 4 unconditional `tet3_pi_not_int` ($1340164183006357435 < {}^3\pi < 1340164183006357436$) & exact $6.66 \times 10^{17}$-digit Lean height bound, open-ended AST/program synthesis loop (`witness_search/ast_synthesizer.py`) running ≥3 closed-loop constraint-guided batches with Lean staging feedback, and formal Exponential-Matrix Vacuum + 2/3-tuple Schanuel consequences. |
| **Gold (High Ambition)** | Everything in Silver **+** **unconditional Lean 4 proof of Gelfond–Schneider** (`GelfondSchneider.lean` with 0 `sorry`, making `exists_transcendental_tet2_eq_two` 100% unconditional) **+** formal Nesterenko / modular-algebra orthogonal conditional reduction or proved obstruction theorem. |
| **Breakthrough (Moonshot)** | Discovery and zero-`sorry` Lean 4 proof of either a **new unconditional theorem** excluding a major structural class of integers $N = {}^4\pi$ or a **fundamentally weaker sufficient hypothesis** strictly orthogonal to Schanuel's Conjecture. |

### Non-Negotiable Acceptance Gates (Every Rung & Final Merge)

```bash
# 1. All Python test suites (including new diophantine_lab & AST synthesizer)
pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ -v

# 2. Hardened decoy gate self-test (must catch both omitted-pi AND ambiguous-(2k+1)pi planted proofs)
python -m redteam_filter.self_test

# 3. Clean Lean 4 + Mathlib build
(cd formal_lean && lake build)

# 4. Zero sorry / axiom / admit / unsafe / native_decide / implemented_by in Verified/
! grep -rnE "\b(sorry|axiom|admit|unsafe|native_decide|implemented_by)\b" formal_lean/PiTower/Verified/

# 5. Kernel #print axioms verification on every public theorem in PiTower/Verified/
#    (must report ONLY [propext, Classical.choice, Quot.sound])
```

Final deliverable: [`curriculum_memory/ROUND2_DISCOVERY_REPORT.md`](curriculum_memory/ROUND2_DISCOVERY_REPORT.md) with the complete updated **Frontier Map** (unconditional theorems, minimal conditional hypothesis lattice, formal impossibility/sharpness meta-theorems, 50k-digit CF/PSLQ findings, AST-synthesis curves, and full obstruction catalog).
