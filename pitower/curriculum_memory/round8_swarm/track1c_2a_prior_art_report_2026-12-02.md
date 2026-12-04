# Track 1(c) and Track 2a research report (2026-12-02)

Read-only turn. Nothing in `iampat/proofs` was modified; no `git commit`, `git push`, `gh` or `lake` was run.
All external material was cloned or fetched into the session scratchpad only.

## Owner brief (15 lines)

1. Distance on `⁴π ∉ ℤ`: unchanged before and after this turn (Round 2 distance). Nothing here bears on it.
2. The Sept 2026 `μ(π) = 2` preprint is OpenAI's, with a Lean 4 proof in `openai/math`. We audited its statement (O1) and scanned its sources; we did not replay it.
3. A 24-hour mechanical replay (standalone Lean v4.34.1 + Mathlib project, comparator on Linux) is feasible. This is the second-party check Tao's table asks for.
4. Roth, Lindemann–Weierstrass, Gelfond–Schneider, Legendre's relation and the `℘` addition theorem already have public Lean 4 proofs (TauCeti, Mathlib master, Karatarakis–Wiedijk). Ledger rows must say `re-formalization`.
5. Ridout, the Mahler `(p/q)^n` results, Schneider's elliptic theorems, 1D Schneider–Lang, Siegel–Bessel, Gel'fond 1949, Brownawell–Waldschmidt, Mahler-method series, Sturmian/Champernowne transcendence, the Mahler classification and qualitative Baker: no prior formal proof found (provisional, `LLM-audited`).
6. lean-eval: every overlapping problem (Roth, Schmidt subspace, Baker–Wüstholz, Lindemann–Weierstrass, Lindemann) is already solved 5 to 8 times. A port earns no first solve. No-Go on external ports.
7. formal-conjectures lists `⁴π ∉ ℤ` itself as an open statement. It is our parked crux, not a 2–4 day target.
8. The only open formal-conjectures statement that looks settleable in 2–4 days is Cookson–Hills convergence. It follows routinely from `μ(π) < 5/2`, so it is conditional on OpenAI's unreplayed proof, with bearing `none`.
9. Recommended: Go on the replay; optional Go on a conditional Cookson–Hills proof inside the side-quest cap; No-Go on lean-eval submissions; relabel the five re-formalization rows.

---

## 1. `leanprover/lean-eval`: overlap and origin audit

**Repository facts (fetched 2026-12-02).**
- https://github.com/leanprover/lean-eval: Apache-2.0, created 2026-04-10, HEAD `51a3f154` (2026-12-02T15:49:54Z), not archived. Leaderboard: https://lean-lang.org/eval/.
- Supported configurations (README, `supported-toolchains.json`):

| Configuration | Lean | Mathlib |
|---|---|---|
| `stable` | `v4.36.0` | `fc4f59e5` |
| `previous-stable` | `v4.35.0` | `07406378` |
| `rc` / `latest` (default) | `v4.37.0-rc1` | `31ce06ea` |

- Our `pitower/formal_lean`: `lean-toolchain` = `leanprover/lean4:v4.36.0`, Mathlib `rev = "v4.36.0"` resolving to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This matches lean-eval `stable` exactly, so no toolchain change is needed for a port. Every problem below omits `supported_configurations`, so all four configurations (including `stable`) are supported.

**Status semantics.**
- `docs/v1-set.md`: the frozen `v1` set was selected on 2026-08-20 as problems with fewer than three accepted results and no public accepted source. Everything else was moved to `archived` with reason `policy` on that date. `archived` therefore means "already solved enough times", not "closed".
- The docs do not say whether archived problems still accept submissions. The leaderboard JSON (`site-data/v2/problems/<id>.json`, generated 2026-12-02T16:06Z) shows accepted results on archived problems after 2026-08-20 (Roth: 2026-08-29 and 2026-09-05; Lindemann–Weierstrass: 2026-08-29). Inference: archived problems still accept submissions but earn no v1 credit.
- Full index: 321 manifests (134 active, 179 archived, 8 draft). No manifest has `group = "open-problems"`. The 8 drafts (`babai_gi`, `coc_strong_normalization`, `designs_exist`, `hyperbolic_viscosity`, `olshanskii_tarski_monster`, `q_tspp`, `rcf_quantifier_elimination`, `zelmanov_restricted_burnside`) are out of scope. `LeanEval/NumberTheory/` was listed in full.

**Overlapping entries (transcendence, irrationality, Diophantine approximation).**

| Problem id | Status | Accepted solves (first) | Our counterpart | Port gap |
|---|---|---|---|---|
| `thue_siegel_roth` | archived | 5 (2026-06-22, Aristotle); sources private | `Round8RothTheorem.roth_not_liouvilleWith` | 4–8 h, untested estimate |
| `schmidt_subspace` | active (v1) | 8 (2026-08-22) | none | not portable |
| `bakerWustholz_linearForms_logs` | active (v1) | 6 (2026-09-21) | `Round8BakerGeneralN.satisfiesBaker_complex` (qualitative only) | not portable: needs an effective bound with explicit constant |
| `lindemann_weierstrass` | archived | 8 (2026-06-14); four sources were public | `Round8LindemannWeierstrass.algebraicIndependent_exp_of_linearIndependent_isAlgebraic` | 2–4 h, untested estimate |
| `lindemann` | archived | 8 (2026-06-14) | `HermiteLindemann.transcendental_exp_one`, `transcendental_pi_of_hermite_lindemann` (over `ℚ`) | 1–2 h (ℚ→ℤ transfer; `isAlgebraic_int_of_isAlgebraic_rat` already in `HermiteLindemann.lean`) |
| `cdt_linearIndependent` | active (v1) | 5 (2026-09-30) | none | not portable |
| `annals_on_approximation_of_reals` (Poëls) | active (v1) | 10 (2026-08-19) | none | not portable |
| `chudnovsky_formula_for_pi_inv` | archived | 10 (2026-07-05) | none | not portable |

Scanned and judged adjacent but without a matching Verified theorem: `annals_linear_subspaces` (de Saxcé, rational approximation to subspaces; active, 9 solves), `sylvester` (active, 0 solves; cube sums, not Diophantine approximation in our sense), `duffin_schaeffer`, `annals_duffin_schaeffer_conjecture`, `pell_solution_convergent`, `dimitrov` (Schinzel–Zassenhaus), `cyclotomic_integer_house_le_two`, `cyclotomic_integer_house_between_two_and_76_33`, `annals_algebraic_integers`, `mihailescu`, `mazur_torsion`, `faltings`, `annals_wilkies_conjecture`, `poincare_siegel_linearisation`, `brun_constant_converges`, `wieferich_g_three`, `unbounded_denominators`. No elliptic-function or Schneider-type problem exists in the catalog.

**Verbatim statements** (from `LeanEval/` at `51a3f154`):

```lean
-- LeanEval/NumberTheory/ThueSiegelRoth.lean
def IsDiophantine (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (p q : ℤ), 0 < q → C / (q : ℝ) ^ ((2 : ℝ) + ε) < |x - (p : ℝ) / (q : ℝ)|

@[eval_problem]
theorem thueSiegelRoth (x : ℝ) (_h_irr : Irrational x)
    (_h_alg : IsAlgebraic ℤ x) : IsDiophantine x := by
  sorry
```

```lean
-- LeanEval/NumberTheory/Lindemann.lean
@[eval_problem]
theorem lindemann :
    Transcendental ℤ (Real.exp 1) ∧ Transcendental ℤ Real.pi := by
  sorry

@[eval_problem]
theorem lindemann_weierstrass {n : ℕ} (x : Fin n → ℂ)
    (h_alg : ∀ i, IsAlgebraic ℚ (x i))
    (h_lin : LinearIndependent ℚ x) :
    AlgebraicIndependent ℚ (fun i => Complex.exp (x i)) := by
  sorry
```

```lean
-- LeanEval/NumberTheory/SchmidtSubspace.lean
@[eval_problem] theorem schmidt_subspace (σ : Type*) [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (L : σ → σ → ℂ)
    (alg : ∀ i j, IsAlgebraic ℚ (L i j)) (ind : LinearIndependent ℂ L)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ s : Finset (σ → ℤ), 0 ∉ s ∧ ∀ x : σ → ℤ,
      ‖∏ i, ∑ j, L i j * x j‖ < ‖x‖ ^ (-ε) → ∃ c ∈ s, ∑ i, c i * x i = 0 := by
  sorry
```

```lean
-- LeanEval/NumberTheory/BakerWustholz.lean (definitions C and modifiedHeight omitted)
@[eval_problem]
theorem bakerWustholz_linearForms_logs
    {n : ℕ} (hn : 0 < n)
    {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    (α : Fin n → K) (hα : ∀ i, α i ≠ 0)
    (b : Fin n → ℤ) {B : ℕ} (hB : 2 ≤ B) (hbB : ∀ i, (b i).natAbs ≤ B)
    (hΛ_ne_zero : (∑ i, (b i : ℂ) * Complex.log (φ (α i))) ≠ 0) :
    Real.log ‖∑ i, (b i : ℂ) * Complex.log (φ (α i))‖
      ≥ -(BakerWustholz.C n (Module.finrank ℚ K)
          * max (Real.log B) (1 / (Module.finrank ℚ K : ℝ))
          * ∏ i, BakerWustholz.modifiedHeight φ (α i)) := by
  sorry
```

```lean
-- LeanEval/NumberTheory/CalegariDimitrovTangLinearIndependent.lean
@[eval_problem]
theorem cdt_linearIndependent :
    letI χ : ZMod 3 → ℂ := ![0, 1, -1]
    LinearIndependent ℚ ![1, riemannZeta 2, ZMod.LFunction χ 2] ∧
    ∀ m n : ℤ, m ≠ -1 → m ≠ 0 → n ≠ -1 → n ≠ 0 → 10 ^ 6 * |m - n| < |n| →
      letI lm := Real.log (1 + 1 / m)
      letI ln := Real.log (1 + 1 / n)
      Irrational (lm * ln) ∧
      (m ≠ n → LinearIndependent ℚ ![1, lm, ln, lm * ln]) := by
  sorry
```

```lean
-- LeanEval/NumberTheory/OnApproximationOfReals.lean (definitions omitted)
@[eval_problem]
theorem theorem_1_1 (n : ℕ) (hn : n ≥ 2) (ξ : ℝ) (hξ : Transcendental ℚ ξ) :
    letI a : ℝ := 1 / (2 - Real.log 2)
    (ω⋆ n ξ : EReal) ≥ (a : EReal) * n := by
  sorry
```

**Port gap detail.**
- Roth: our theorem is `∀ α : ℝ, IsAlgebraic ℚ α → 2 ≤ (minpoly ℚ α).natDegree → ∀ μ : ℝ, 2 < μ → ¬ LiouvilleWith μ α`. The bridge needs four lemmas:
  1. `IsAlgebraic ℤ` to `IsAlgebraic ℚ`;
  2. `Irrational` to minpoly degree at least 2;
  3. `¬ LiouvilleWith (2 + ε)` to a fixed constant for all large `q`;
  4. a positive minimum of `|x - p/q|` over the finitely many small `q` (irrationality), giving the strict inequality.

  The import closure is 14 PiTower modules (11,636 lines), all of which must be inlined under `Submission/`.
- Lindemann–Weierstrass: the statement is the same up to argument order. The closure is 34 modules (26,093 lines).
- All hours above are untested estimates.
- The generated per-problem workspace `lakefile.toml` (for example `generated/thue_siegel_roth/`) also requires `Vilin97/lean-pool`, `AxiomMath/CFSG` and `AxiomMath/Stacks`, and `lake` clones these even when they are not imported. TauCeti is required by the root lean-eval lakefile (all configurations), not by the per-problem workspace. Comparator accepts the axioms `propext`, `Quot.sound` and `Classical.choice`, which our Gate 4 already guarantees.

**§6.1 origin and licence notes.**
- `leanprover/lean-eval`, `leanprover/lean-eval-generator`: Lean FRO, Apache-2.0.
- `Vilin97/lean-pool`: Vasily Ilin, University of Washington, Seattle (GitHub profile).
- `AxiomMath/CFSG`, `AxiomMath/Stacks`: Axiom Math, org location "United States of America".
- `TauCetiProject/TauCeti` (required by the root lean-eval lakefile): Apache-2.0, "AI-authored" library; the site lists an Anthropic grant (30 Oct 2026). The org profile gives no location, so origin is **unclear** by our criteria. The `humanfia` org also gives no location (unclear).
- No Israeli-origin item was found. Nothing was installed.
- Submission terms (https://lean-lang.org/eval/submit/):
  - install two GitHub Apps (Lean Eval Source Reader, `lean-eval-bot`) on the source repository;
  - the encrypted source archive may be kept indefinitely;
  - by default the accepted `Submission/` source is published under Apache-2.0 two months after acceptance.

  These are owner decisions. Nothing was prepared for posting.

**Verdict.** No-Go on lean-eval ports. Each would be the sixth to ninth solve of a saturated problem and earns no v1 credit. It would cost a few hours of packaging, plus the transitive-dependency review above.

---

## 2. §6.9 dated prior-art sweep (2026-12-02)

**Searched:**
- web search;
- the Isabelle AFP number-theory index and entry abstracts;
- Mathlib master `6ef528c` (2026-12-02T18:14Z): paths, plus `Transcendental/Lindemann/Basic.lean`;
- TauCeti `0c703d5`: paths, plus the headline declarations of the files named below;
- `Vilin97/lean-pool` `01db1d7`: paths;
- `openai/math` `3344da5`: paths;
- the lean-eval catalog and leaderboard JSON;
- `google-deepmind/formal-conjectures` `339eb89`.

**Not searched:**
- Coq/Rocq and HOL libraries directly (web search only);
- Lean Zulip full text;
- GitHub code search (needs authentication);
- private lean-eval sources;
- `humanfia/lean-eval` and `Vilin97/lean-eval-speedrun`, which were public at submission and now return 404.

For TauCeti, the full declaration list of each file named below was read, except where a row says "not read".

Extra finding for Track 1(a): TauCeti `NumberTheory/UnitEquation/Thue/Mahler.lean` (first commit 2026-11-06) proves finiteness of coprime solutions of the Thue–Mahler equation `G(x, y) = m·k`, `k` an `S`-unit. It is conditional on the hypothesis that unit equations `aX + bY = 1` have finitely many solutions in finitely generated subgroups of `Kˣ` (`finite_setOf_isCoprime_eval_homogenize_eq_mul_of_forall_finite`). Whether TauCeti proves that `S`-unit finiteness unconditionally was not established either way (`UnitEquation/FinitelyGenerated.lean` was seen only by its first declaration).

| Pillar (our module) | Classification | Evidence |
|---|---|---|
| Roth 1955, `μ(α) = 2` (`Round8RothTheorem`) | **re-formalization** | TauCeti `IsAlgebraic.not_liouvilleWith`, `IsAlgebraic.irrationalityExponent_eq_two` in `TauCeti/NumberTheory/DiophantineApproximation/Roth/Theorem.lean`: first commit 2026-10-18, no `sorry`/`axiom` by grep across `Roth/`. Also lean-eval `thue_siegel_roth`: 5 accepted, first 2026-06-22, sources not public. Ours was added 2026-12-02. |
| Ridout 1957 finite set (`Round8RidoutFiniteSet`, `RidoutPrimePower`, `RidoutThreeTermCore`) | **first formalization** (provisional, no Lean 4/Coq/Isabelle match found 2026-12-02), with a partial prior for the sparse-series corollaries | No "Ridout" or p-adic Roth declaration found. lean-eval Schmidt is archimedean only. TauCeti `Roth/Lacunary.lean` has `transcendental_tsum_inv_pow_pow` (`∑ b^(-c^n)`, `c ≥ 3`, via Roth), which overlaps our sparse-series corollaries but not Ridout. TauCeti `Subspace/` files mention finite places (`FinitePlace K`), but no completed subspace or Ridout theorem appears in the declarations read (`Exceptional`, `Reduction`, `GeneralizedRothLemma`); the other `Subspace/` files were not read. |
| Mahler 1957 `‖(p/q)^n‖`; Dickson–Pillai `(3/2)^k` threshold (`Round8ChampernowneTwoAndMahlerPow`, `Round8MahlerCompositePowAndRidoutThue`) | **first formalization** (provisional, 2026-12-02) | None found. |
| Schneider 1937 elliptic theorems: `ω`, CM `τ` and `j(τ)`, `℘(u)`, `℘(βu)`, `exp(βu)`, `η/ω` (`Round8Schneider*`) | **first formalization** (provisional, 2026-12-02) | TauCeti `Transcendental/SchneiderLang/Auxiliary.lean` has auxiliary-function lemmas only. No elliptic transcendence theorem found in Lean, AFP or Coq. |
| Weierstrass `ζ`, quasi-periods, Legendre's relation (`Round8WeierstrassZetaAndLegendre`) | **re-formalization** | Isabelle AFP `Elliptic_Functions` (Eberl, Bordg, Li, Paulson, 2025-05-22) covers `ζ`, `η₁`, `η₂` and Legendre's relation. Lean 4: TauCeti `quasiPeriod_legendre_covolume` (`Weierstrass/Legendre.lean`, first commit 2026-11-24) and `Weierstrass/Zeta.lean`. Also `lean-pool/Chudnovsky/Quasiperiods.lean` and `ldct/lean-eval-chudnovsky/Submission/Pi/Quasiperiods.lean` (not read). |
| `℘` addition and duplication (`Round8WeierstrassAdditionAndDuplication`) | **re-formalization** (addition); duplication partly | TauCeti `weierstrassP_add`, `derivWeierstrassP_add` (`Elliptic/AdditionTheorem.lean`, first commit 2026-11-04), `weierstrassZeta_add`, `weierstrassSigma_two_mul` (`Weierstrass/Addition.lean`). A `℘` duplication formula was not seen by name. Isabelle: the ITP 2026 paper (LIPIcs.ITP.2026.23) is known from a search snippet only. |
| 1D Schneider–Lang, `schneider_lang_card_bound` (`Round8SchneiderLangCardBound`) | **first formalization** (provisional, 2026-12-02) | Karatarakis–Wiedijk (arXiv 2603.24823) prove Gelfond–Schneider only, per the abstract. TauCeti has the auxiliary file only. |
| Gelfond–Schneider (`GelfondSchneider`) | **re-formalization** | Karatarakis & Wiedijk, arXiv 2603.24823 (March 2026); TauCeti `GelfondSchneider/Theorem.lean` `transcendental_rpow`. |
| Siegel 1929: `1, J₀(r), J₁(r)` ℚ-independent and `μ(J₁(r)/J₀(r)) = 2` (`Round8SiegelBessel*`, `Round8BesselRatioIrrationalityExponent`) | **first formalization** (provisional, 2026-12-02) | TauCeti `EFunction/Basic.lean`, `EFunction/Series.lean` and `GFunction.lean` give definitions and analytic API only. `SpecialFunctions/Bessel/J.lean` has series and integral representations only. No Siegel theorem found. |
| Gel'fond 1949 cubic `trdeg ≥ 2`; Brownawell–Waldschmidt (`Round8GelfondCubicBoundary`, `Round8BrownawellWaldschmidt*`) | **first formalization** (provisional, 2026-12-02) | TauCeti `GelfondSchneider/Gelfond/Theorem.lean` is Gelfond's 1934 proof of Gelfond–Schneider (`transcendental_cpow`), not the 1949 result. `Transcendental/Waldschmidt/Interpolation/` (all files) is interpolation-matrix machinery with no main theorem. `Schanuel.lean` has only `one_le_trdeg_adjoin_exp` and consequences conditional on Schanuel. |
| Mahler order-1 series: Thue–Morse, paperfolding, Fermat `∑ 1/(2^(2^k)+1)` (`Round8ThueMorseMahler`, `Round8MahlerOrderOneAndPaperfolding`, `Round8MahlerPolyGrowthAndFermat`) | **first formalization** (provisional, 2026-12-02) | None found. TauCeti `RingTheory/PowerSeries/MahlerDerivation.lean` is the derivation `(1+X) d/dX` on power series, unrelated to Mahler's functional-equation method. |
| Sturmian words, all bases `b ≥ 2`; Champernowne, all bases (`Round8SturmianWordTranscendence`, `Round8ChampernowneTranscendence`, `Round8ChampernowneTwoAndMahlerPow`) | **first formalization** (provisional, 2026-12-02) | `lean-pool/Champernowne` proves normality (`champernowne_normal`), not transcendence. |
| Mahler A/S/T/U classification, `e ∈ S`, invariance, LeVeque `U_m` (`Round8MahlerClassification`, `Round8MahlerInvarianceAndLeveque`) | **first formalization** (provisional, 2026-12-02), with a partial prior for exponent invariance | TauCeti defines `mahlerExponent` and `algebraicApproximationExponent`, with invariance under rational Möbius maps, values at algebraic points and Wirsing-type bounds (`MahlerExponent.lean`, `AlgebraicExponent.lean`, `Wirsing.lean`). No A/S/T/U class definitions were found by name. Ours is invariance under algebraic dependence, a different statement. `openai/math` `OAI/Analysis/Mahler/` is the convex-body Mahler conjecture, unrelated. |
| Extra row: Hermite–Lindemann and Lindemann–Weierstrass (`HermiteLindemann`, `Round8LindemannWeierstrass`) | **re-formalization** | Mathlib master `NumberTheory/Transcendental/Lindemann/Basic.lean` `algebraicIndependent_exp` (landed 2026-12-01T12:16Z); AFP `Hermite_Lindemann` (Eberl, 2021); Coq (Bernard et al.); TauCeti `Lindemann/Theorem.lean` (2026-10-23); lean-eval public solutions. |
| Extra row: qualitative Baker (`Round8BakerGeneralN`) | **first formalization** (provisional, 2026-12-02) | TauCeti `Transcendental/Baker/` (`Delta`, `MDeriv`, `Padic/*`) is machinery only, with no qualitative theorem. lean-eval `bakerWustholz_linearForms_logs` (6 private solves) is the effective bound under `Λ ≠ 0`, a different statement. |

Per §6.9 every `first formalization` row stays `LLM-audited` until the external referee named under §6.1 confirms it.

---

## 3. Bounded 24-hour Track 2a scout

### 3a. `google-deepmind/formal-conjectures` triage

**Repository facts.** Apache-2.0, HEAD `339eb89` (2026-12-02T08:56Z), toolchain `v4.33.1`. Our proofs would need to build on their toolchain, or be linked through their `formal_proof` attribute. Contributions require the Google CLA.

**Our primary target is listed there as open:**

```lean
-- FormalConjectures/Wikipedia/Transcendental.lean
@[category research open, AMS 11 33]
theorem pi_pow_pi_pow_pi_pow_pi_not_integer : ¬ ∃ (n : ℤ), π ^ π ^ π ^ π = n := by
  sorry
```

This is `⁴π ∉ ℤ`, the parked crux. It is not a 2–4 day candidate.

**Closest statements to the Verified stack (signatures checked):**

1. `Constant7a.irrationalityExponent_of_algebraic` (category `research solved`, body `sorry`). Ours plus `irrationalityExponent_ratCast` closes it in about 1–2 h (untested). It settles nothing open, and TauCeti has the same theorem.
   ```lean
   theorem irrationalityExponent_of_algebraic {x : ℝ} (hx : IsAlgebraic ℚ x) :
       irrationalityExponent x ≤ 2 := by
     sorry
   ```
2. `Constant7a.two_le_irrationalityExponent` (category `textbook`, `sorry`). This is Dirichlet; under 1 h via our `liouvilleWith_two_of_irrational`.
3. `FlintCooksonHills.cookson_hills_series_converges` (category `research open`).
   ```lean
   theorem cookson_hills_series_converges :
       Summable (fun n : ℕ =>
         1 / ((((n + 1) : ℝ)^3) * (Real.cos (n + 1)^2))) := by
     sorry
   ```
   - It follows from `μ(π) < 5/2` by the same dyadic spacing argument as Flint–Hills, with `α = 1/π`. The shifted residue satisfies `‖qα − 1/2‖ ≥ ‖2qα‖/2`, and two near-misses differ by `(q − q′)α`, so the spacing step is unchanged. The block sums are `O(K^(2ν−5))`.
   - 60-second check: the reduction inequality held for every `q < 2·10⁵`. Dyadic block sums up to `2^18` show isolated near-miss spikes, as Flint–Hills does; this is no evidence for convergence either way.
   - Lean cost: adapt about 350 lines (`OAI/.../Analysis/DyadicSpacing.lean`, 161; `FlintSine.lean`, 160; `FlintConsequence.lean`, 31), conditional on `PiEventualLowerBound`. Estimate 1–3 days, untested. Reusing OpenAI's Apache-2.0 code needs owner approval and attribution under the clean-room rule. Alternatively, write it clean-room against the hypothesis.
   - Classification: `routine` (conditional on an unreplayed third-party proof); bearing `none`.
4. `transcendental_gamma_one_div_four` (`research solved`, `sorry`) and `Constant7b.irrational_gamma_one_div_four`. These are Track 1(b) targets and need Chudnovsky's algebraic independence. TauCeti's `lemniscateConstant_eq_Gamma` and `legendreK_one_div_sqrt_two` are usable tools.
5. Genuinely open and not settleable in 2–4 days with our stack:
   - Erdős 1049, Erdős 1050 (transcendental variant), 247 and 257;
   - Bugeaud 10.2/10.3 (`‖eⁿ‖`);
   - equidistribution of `(3/2)^n` mod 1;
   - Mahler's Z-numbers;
   - the four exponentials conjecture;
   - transcendence of `e + π`, `π^π` and `Γ(1/n)`.

**Verdict.** Only one open statement (Cookson–Hills) is plausibly settleable in 2–4 days, and only conditionally on OpenAI's proof. It is routine and has no bearing on `⁴π`.

### 3b. Second-party check of the Sept 2026 `μ(π) = 2` preprint

**Identity and status (dated 2026-12-02).**
- OpenAI, "The irrationality exponent of π is 2", OpenAI Math Release preprint dated 2026-09-24, in https://github.com/openai/math (Apache-2.0; repo created 2026-10-06). Paper: `preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf`, TeX in `build/`.
- Unrefereed.
- Tao's row 7a (https://teorth.github.io/optimizationproblems/constants/7a.html) lists it with an asterisk "pending a second party" and states that the Lean formalization "has not been replayed here".
- formal-conjectures `OptimizationConstants/7a.lean` marks `c7a_eq_two` `research solved` with a `formal_proof` link to `lean/ComparatorChallenges/PiExponent.lean`.

**Claimed mechanism** (from `main.tex`, "The proof in outline").
- It uses an interpolation determinant (Laurent's method) combined with Roth-style many variables and successively chosen approximation denominators.
- Monomials in `Y, X₁..X_m` fill a weighted simplex. Jets are taken along logarithmic curves `Y = 1 + t`, `X_i = c_{ji} + u_i + log(1+t)` at centres `c_{ji} = 2πi·j·p_i/q_i`.
- An interpolation theorem gives a nonzero minor over `ℚ(i)`. Its proof uses local multiplicity, a curve inequality, a blow-up and Serre vanishing.
- The arithmetic lower bound is compared with an analytic upper bound. The latter comes from translating each row to the exact periods `2πij` and from Taylor-degree collisions ("quadratic saving").
- The threshold `Q(ν)` is ineffective. The Flint–Hills convergence follows as a corollary.
- I read the outline only, not the interpolation, determinant and conclusion sections. No flaw is claimed or excluded by this report.

**O1 statement audit** (the comparator challenge, verbatim):

```lean
theorem main :
  (∀ ν : ℝ, 2 < ν → ∃ Q : ℤ, 2 ≤ Q ∧
    ∀ p q : ℤ, Q ≤ q →
      (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) ∧
  sSup {ν : ℝ | 0 < ν ∧
    Set.Infinite {r : ℚ | 2 ≤ r.den ∧
      0 < |Real.pi - (r : ℝ)| ∧
      |Real.pi - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} = 2 := by
  sorry
```

- Conjunct 1 is the full claim `μ(π) ≤ 2`, for all integer `p` and all `q ≥ Q ≥ 2`, reduced or not. `rpow` has a positive base, so there is no `0^x` or negative-base degeneracy. `Real.pi` is Mathlib's, and the file imports only Mathlib. It is not vacuous.
- Conjunct 2: `sSup` on `ℝ` returns `0` for empty or unbounded sets, so `= 2` forces the set to be nonempty and bounded. This is the exact value, including the Dirichlet side.
- `PiExponent.json`: `solution_module = OAI.NumberTheory.PiExponent.Main`, `permitted_axioms = [propext, Quot.sound, Classical.choice]`, `enable_nanoda = false`. `Main.lean` states `main` with the identical type.

**Static scan. This is not a replay and not a proof check.**
- At commit `3344da5` (the commit Tao's row cites, and main HEAD 2026-11-25), the PiExponent subtree is `8a202af0`, identical to the tree scanned.
- 869 files, about 95k lines.
- Zero matches of our Gate 4 token list (`sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `opaque`, `unsafe`, `elab`/`macro`/`notation`, `#eval`, …).
- Imports: Mathlib, its own subtree, and `Lean.Elab.Tactic.Omega` only.
- Toolchain `v4.34.1`. `lake-manifest.json` pins Mathlib to upstream `https://github.com/leanprover-community/mathlib4.git` at `d13f23b723b8a846827a245b89c10fc7d3f11612`. `lean/patches/` holds 20 compatibility patches for third-party packages and none for Mathlib, so `Real.pi`, `rpow` and `sSup` in the statement are upstream Mathlib's.
- The subtree has no `public import` lines.
- This rules out only crude problems.

**Follow-ups using the same method** (abstracts only):
- Liu–Jiang–Zhang, arXiv 2610.10192: `μ(log r) = 2`.
- G. V. Chudnovsky, arXiv 2610.28079 and 2611.30820: linear forms in logarithms with the best exponent, ineffective.
- G. V. & D. V. Chudnovsky, arXiv 2610.31112: real CM elliptic periods have `μ = 2`, including the lemniscate period; `μ(Ω^n) = O(n log 2n)`; the determinant argument is Lean-verified relative to classical inputs.
- Bai, arXiv 2609.11276: `μ(π) < 7.1019` by classical means.

**Recommendation: Go on a bounded 24-hour mechanical replay** (CLAUDE.md §1.1: kernel replay, not a prose audit).
- Build a standalone Lake project pinned to `v4.34.1` and Mathlib `d13f23b7`, containing only the PiExponent subtree and the challenge file.
- Run `lake build`, then `comparator` on `PiExponent.json` on Linux.
- Do not use OpenAI's full lakefile. Its manifest lists 59 packages, 20 of them patched, some of unclear origin (for example `lana-agents/iut`, `alonamaloh/schoenflies-lean`). The subtree needs none of them.
- Untested cost estimate: 1–4 h on a CI-class Linux runner after the Mathlib cache.
- Reporting a successful replay to Tao's table or anywhere external needs owner sign-off.

**Bearing on PiTower.**
- On `⁴π ∉ ℤ`: none. `μ(π) = 2` is about rational approximation to π alone; the target is exact integrality of `π^(π^(π^π))`.
- The method (interpolation determinants on logarithmic curves) is a mechanism the Fable seat may read. Under §6.11 a mechanism is not distance.
- For Track 1(b): `μ(ϖ) = 2` (if the Chudnovskys' claim holds) does not give transcendence of `ϖ` or `Γ(1/4)`.

---

## Go / No-Go summary

| Item | Decision | Reason |
|---|---|---|
| lean-eval ports (Roth, LW, Lindemann) | No-Go | Problems saturated; no first-solve value; transitive dependency and submission terms need owner review |
| lean-eval Schmidt, Baker–Wüstholz, CDT, Poëls | No-Go | No counterpart in Verified |
| Ledger relabel (Roth, LW/HL, GS, Legendre/ζ/η, ℘ addition) | Go | Public Lean 4 priors found |
| `μ(π) = 2` comparator replay (24 h) | Go | Mechanical second-party check; statement audited; standalone build avoids unclear dependencies |
| Cookson–Hills conditional proof (1–3 days) | Optional, owner call | Routine, conditional, bearing `none`; counts against the §6.5 cap unless filed under Track 1 `Library` |
| formal-conjectures Roth/Dirichlet proofs | Low value | TauCeti already has them; needs CLA and `v4.33.1` |
| Other formal-conjectures open statements | No-Go | Genuinely open; nothing in the stack reaches them in 2–4 days |

---

## Sources (all accessed 2026-12-02)

- lean-eval repo: https://github.com/leanprover/lean-eval (HEAD `51a3f154c53b0129be8278bc89eefbd59ba4f250`); leaderboard https://lean-lang.org/eval/; submit terms https://lean-lang.org/eval/submit/
- lean-eval problem pages: https://lean-lang.org/eval/problems/thue_siegel_roth/ and the JSON at `https://lean-lang.org/eval/site-data/v2/problems/<id>.json` for `thue_siegel_roth`, `schmidt_subspace`, `bakerWustholz_linearForms_logs`, `lindemann_weierstrass`, `lindemann`, `cdt_linearIndependent`, `annals_on_approximation_of_reals`, `chudnovsky_formula_for_pi_inv`, `annals_linear_subspaces`, `sylvester`
- lean-eval v1 selection: https://github.com/leanprover/lean-eval/blob/main/docs/v1-set.md
- TauCeti (commit `0c703d5`): https://github.com/TauCetiProject/TauCeti
  - Roth: https://github.com/TauCetiProject/TauCeti/blob/0c703d5/TauCeti/NumberTheory/DiophantineApproximation/Roth/Theorem.lean
  - Lacunary: https://github.com/TauCetiProject/TauCeti/blob/0c703d5/TauCeti/NumberTheory/DiophantineApproximation/Roth/Lacunary.lean
  - Legendre: https://github.com/TauCetiProject/TauCeti/blob/0c703d5/TauCeti/Analysis/SpecialFunctions/Elliptic/Weierstrass/Legendre.lean
  - ℘ addition: https://github.com/TauCetiProject/TauCeti/blob/0c703d5/TauCeti/Analysis/SpecialFunctions/Elliptic/AdditionTheorem.lean
  - Lindemann: https://github.com/TauCetiProject/TauCeti/blob/0c703d5/TauCeti/NumberTheory/Transcendental/Lindemann/Theorem.lean
  - Gelfond–Schneider: https://github.com/TauCetiProject/TauCeti/blob/0c703d5/TauCeti/NumberTheory/Transcendental/GelfondSchneider/Theorem.lean
  - Thue–Mahler: https://github.com/TauCetiProject/TauCeti/blob/0c703d5/TauCeti/NumberTheory/UnitEquation/Thue/Mahler.lean
  - Lemniscate: https://github.com/TauCetiProject/TauCeti/blob/0c703d5/TauCeti/Analysis/SpecialFunctions/EllipticIntegral/Lemniscate.lean
  - Site: https://taucetiproject.org
- Mathlib master (commit `6ef528c`): https://github.com/leanprover-community/mathlib4/blob/6ef528c/Mathlib/NumberTheory/Transcendental/Lindemann/Basic.lean
- Isabelle AFP: https://www.isa-afp.org/entries/Elliptic_Functions.html, https://www.isa-afp.org/entries/Hermite_Lindemann.html, https://www.isa-afp.org/entries/Transcendence_Series_Hancl_Rucki.html, https://www.isa-afp.org/entries/Pi_Transcendental.html, https://www.isa-afp.org/entries/E_Transcendental.html, https://www.isa-afp.org/entries/Liouville_Numbers.html
- Gelfond–Schneider in Lean 4: https://arxiv.org/abs/2603.24823
- ITP 2026 elliptic-function paper (snippet only): https://drops.dagstuhl.de/storage/00lipics/lipics-vol382-itp2026/LIPIcs.ITP.2026.23/LIPIcs.ITP.2026.23.pdf
- lean-pool: https://github.com/Vilin97/lean-pool (commit `01db1d7`)
- formal-conjectures (commit `339eb89`): https://github.com/google-deepmind/formal-conjectures
  - 7a: https://github.com/google-deepmind/formal-conjectures/blob/339eb89/FormalConjectures/OptimizationConstants/7a.lean
  - Flint/Cookson–Hills: https://github.com/google-deepmind/formal-conjectures/blob/339eb89/FormalConjectures/Wikipedia/FlintCooksonHills.lean
  - Transcendental: https://github.com/google-deepmind/formal-conjectures/blob/339eb89/FormalConjectures/Wikipedia/Transcendental.lean
- Tao's row 7a: https://teorth.github.io/optimizationproblems/constants/7a.html
- OpenAI preprint and Lean (commit `3344da5`):
  - Paper: https://github.com/openai/math/blob/3344da5/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf
  - Challenge: https://github.com/openai/math/blob/3344da5/lean/ComparatorChallenges/PiExponent.lean and `PiExponent.json`
  - Proof: https://github.com/openai/math/blob/3344da5/lean/OAI/NumberTheory/PiExponent/Main.lean
  - Scope note: https://github.com/openai/math/blob/3344da5/lean/docs/017.md
- Follow-ups and context: https://arxiv.org/abs/2610.10192, https://arxiv.org/abs/2610.28079, https://arxiv.org/abs/2611.30820, https://arxiv.org/abs/2610.31112, https://arxiv.org/abs/2609.11276, https://arxiv.org/abs/2610.17090
- Cookson–Hills background: https://mathworld.wolfram.com/CooksonHillsSeries.html, https://arxiv.org/abs/1104.5100, https://arxiv.org/abs/1807.02955

---

## Addendum (2026-12-02T20:34Z, Promo 18 Prior-Art Follow-Up)

Additional dated §6.9 search conducted by `Claude Opus 5.5` during the Promo 18 statement audit:

1. **Chudnovsky (1976) algebraic independence (`Round8ChudnovskyPiGammaQuarter`, `Round8ChudnovskyPiGammaThird`):**
   - `chudnovsky_pi_div_omega1_eta1_div_omega1_algIndep` (all algebraic `g₂, g₃`), `chudnovsky_pi_gamma_quarter_algIndep` / `transcendental_gamma_quarter`, `chudnovsky_pi_gamma_third_algIndep` / `transcendental_gamma_third`, and `chudnovsky_pi_gamma_sixth_algIndep` / `transcendental_gamma_one_sixth`: **first formalization** (provisional, `LLM-audited` `2026-12-02`).
   - Verified that `Vilin97/lean-pool` (`LeanPool/Chudnovsky/`) and `ldct/lean-eval-chudnovsky` formalize Chudnovsky's fast `1 / π` series (`chudnovskySum_eq_pi_inv`, Milla's paper) and quasi-periodicity / Legendre only, not Chudnovsky's 1976 algebraic independence theorem.
   - Verified `google-deepmind/formal-conjectures` lists `transcendental_gamma_one_div_{two,three,four,six}` as `research solved` with `sorry` bodies (no public Lean proof).
   - Verified `TauCetiProject/TauCeti` (`main`) has no Gamma-value transcendence, no Nesterenko, and only definitions for `E`-functions (no Siegel 1929 algebraic independence of `J₀(α), J₀'(α)` or Siegel–Shidlovskii).
   - Verified `arXiv:2610.26539` covers irrationality exponent `2` for the lemniscate period only, not transcendence.

2. **Reclassification of Ridout and Thue–Mahler rows (`rwst/Subspace-Theorems`):**
   - Found public repository `rwst/Subspace-Theorems` (Ralf Stephan, Apache-2.0, latest commit seen `2026-11-06`), which claims sorry-free, standard-axiom Lean 4 proofs of the `S`-adic Subspace Theorem, Ridout (`Rat.finite_setOf_ridout`), `p`-adic Roth, and Thue–Mahler over `ℚ`.
   - We did not compile, replay, or audit the axioms of `rwst/Subspace-Theorems`. Under §6.9 conservative classification, our Ridout (`Round8RidoutPrimePower`, `Round8RidoutTwoSidedCore`, `Round8RidoutFiniteSet`, `Round8RidoutThreeTermCore`) and Thue–Mahler (`Round8ThueMahlerEquation`) rows are conservatively relabeled **`re-formalization (claimed prior: rwst/Subspace-Theorems, unreplayed)`** (with `TauCetiProject/TauCeti` `UnitEquation/Thue/Mahler.lean` remaining a conditional partial prior).

---

## Addendum 2 (2026-12-02T22:47Z, Promo 20 Prior-Art Follow-Up)

Additional dated §6.9 search conducted by `Claude Opus 5.5` during the Promo 20 statement audit:

- **Siegel–Shidlovskii (1959, strict-sense, `ℚ`-coefficients)** (`Round8SiegelShidlovskiiAndBessel`: `siegel_shidlovskii_relation_count`, `siegel_shidlovskii_rank`, `siegel_shidlovskii_linear_indep_rat`, `siegel_shidlovskii_alg_indep`): **first formalization** (provisional, `LLM-audited` `2026-12-02`).
- **Siegel (1929) full Bessel algebraic independence** (`siegel_1929_bessel_algIndep`, `transcendental_besselJ_zero_of_isAlgebraic_ne_zero`, `transcendental_besselJ_one_of_isAlgebraic_ne_zero`, `transcendental_besselJ_ratio_of_isAlgebraic_ne_zero`, `transcendental_besselJ_nat_of_isAlgebraic_ne_zero`, `siegel_1929_bessel_real_algIndep`): **first formalization** (provisional, `LLM-audited` `2026-12-02`).
- Searched pinned Mathlib (`fc4f59e`), Isabelle AFP, Coq/Rocq, `TauCetiProject/TauCeti`, `rwst/Subspace-Theorems`, `Vilin97/lean-pool`, `google-deepmind/formal-conjectures`, `leanprover/lean-eval`, and arXiv: no prior formalization of `E`-function algebraic independence or Bessel transcendence found. (Note: `o3_siegel_shidlovskii_needs_ne_zero` is a joint witness at `α = 0, T = X`; separate isolated witnesses for `α ≠ 0` and `T(α) ≠ 0` are scheduled in Wave 29 `W29-E1`.)

---

## Addendum 3 (2026-12-03T00:12Z, Promo 21 Prior-Art Follow-Up)

Additional dated §6.9 search conducted by `Claude Opus 5.5` during the Promo 21 statement audit (pinned Mathlib, `google-deepmind/formal-conjectures` `FormalConjectures/Wikipedia/RiemannZetaValues.lean`, and web search):

- **Mahler (1932) Metric Theorem** (`Round8MahlerMetricAlmostEveryS`: `mahler_1932_ae_mahlerExponentLE` with `w_n ≤ 4n`, `mahler_1932_ae_isMahlerS`, `mahler_1932_volume_not_isMahlerS`, `mahler_1932_volume_isMahlerT_or_U`): **first formalization** (provisional, `LLM-audited` `2026-12-02`, `bearing: none`). Mathlib has only degree-1 Liouville measure zero (`NumberTheory/Transcendental/Liouville/Measure.lean`), with no Mahler `A/S/T/U` classification.
- **Triple algebraic independence `(e^α, J₀(α), J₁(α))`** (`Round8ExpBesselTripleAlgIndep`: `algIndep_exp_besselJ_zero_one`, `_real`, `algIndep_exp_besselJ_zero`, plus isolated `α = 0` and `T(α) = 0` O3 controls for `siegel_shidlovskii_alg_indep`): **first formalization** (provisional, `LLM-audited` `2026-12-02`, `bearing: none`; classical corollary of Siegel 1929 / Shidlovskii 1959).
- **Generalized exponential-integral `E`-functions of arbitrary transcendence degree `m + 1`** (`Round8IteratedExpIntegralAlgIndep`: `algIndep_iterEin`, `_real`, `algIndep_iterEin_at_one` for `φ_k(z) = ∑ z^n / (n^k n!)`, where `φ_1(z) = -Ein(-z) = ∫_0^z (e^t - 1)/t dt`): **first formalization** (provisional, `LLM-audited` `2026-12-02`, `bearing: none`).
- **Ball–Rivoal (2000/2001) foundation (`Round8BallRivoal*`, Wave 30):**
  - `Round8BallRivoalSandwichAndWrappers`: Nesterenko sandwich criterion (`sandwich_rank`, `sandwich_core`, `dirichlet_simultaneous`): **first formalization** (provisional, `LLM-audited` `2026-12-02`, `bearing: none`); conditional wrappers (`infinite_irrational_at_odd_of_rankGrowth`, `infinite_irrational_zetaR_odd`, `finrank_riemannZeta_odd_unbounded`) are tagged **`restatement (conditional)`** (`bearing: none`) until Wave 31 lands unconditional `RankGrowth`.
  - Foundation leaves (`Round8BallRivoalLcmBddAndLagrangeCoeffs`, `Round8BallRivoalLagrangeBrick`, `Round8BallRivoalPartialFractionsAndSymmetry`, `Round8BallRivoalTsumPartialFractions`, `Round8BallRivoalKernelBounds`): **`routine`** (`bearing: none`).
  - Upstream `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/RiemannZetaValues.lean`, fetched `2026-12-02`) lists `infinite_irrational_at_odd` as `@[category research solved]` with body `sorry` and no `formal_proof` attribute; no prior formalization of Ball–Rivoal in Lean 4, Isabelle AFP, or Coq was found (Coq has Apéry `ζ(3)` by Mahboubi–Sibut-Pinote; AFP has `ζ(3)` by Eberl). (Note: upstream `irrational_five` cites an unrefereed Sept 2026 Zenodo preprint by A. Fauzan with fork links `mo271/formal-conjectures` / `mo271/Zeta5`, body still `sorry`; not endorsed or relied on here.)

---

## Addendum 4 (2026-12-03T00:32Z, Strike #5 Triage & Ball–Rivoal Promo 22 Prior-Art Correction)

Dated `2026-12-03` follow-up search by `Claude Opus 5.5` (correcting the "no prior formalization of Ball–Rivoal" line in Addendum 3 above):

1. **Ball–Rivoal (2000/2001) (`Round8BallRivoalOddZeta`, Promo 22):**
   - Found public Lean 4 repository `CoolRmal/odd-zeta-irrationality` (Apache-2.0, self-reported sorry-free, unreplayed by us), whose Theorem 8.1 (`OddZeta.exists_zeta_ne_ratCast_of_odd`) states that for every odd `r ≥ 3`, some odd `ζ(s)` with `s ∈ [r + 2, 6r - 1]` is irrational, immediately implying infinitude of irrational odd zeta values.
   - Under §6.9 O5 (one novelty tag per row), our Ball–Rivoal rows are classified as:
     * `infinite_irrational_at_odd`, `infinite_irrational_zeta_odd_real`: **`re-formalization (claimed prior: CoolRmal/odd-zeta-irrationality, unreplayed; fetched 2026-12-03)`**, `bearing: none` (`Library`). (Note: upstream `google-deepmind/formal-conjectures` `infinite_irrational_at_odd` remains `sorry` with no `formal_proof` link.)
     * `ball_rivoal_rank_growth`, `ball_rivoal_rank_at_explicit_s`, `ball_rivoal_finrank_riemannZeta_odd_unbounded`, and `br_linear_form`: **`first formalization` (provisional, `LLM-audited` `2026-12-03`, `bearing: none`)** — no Lean 4, Isabelle AFP, or Coq formalization of the Ball–Rivoal `ℚ`-dimension growth theorem was found (`CoolRmal/odd-zeta-irrationality` proves the infinitude/interval form only, not `finrank ℚ`).
   - O3 status: `o3_even_a_gives_even_zeta` is a kernel parity sanity control at a degenerate instance `(a, r, n) = (2, 0, 0)`; hypothesis necessity of `Odd a` and `Even n` in `br_linear_form` is marked `necessity: open`.
2. **Strike #5 candidate audit (`2026-12-03`):**
   - **Siegel (1929) full rational-parameter Bessel `K_λ(α), K_λ'(α)` (`λ ∉ ℤ_{<0} ∪ (ℤ + 1/2)`):** no prior formalization found across Lean, Isabelle, or web search (selected as Strike #5).
   - **Nishioka (1990) Mahler algebraic independence (via Adamczewski 2022 `arXiv:2210.14528`):** no prior formalization found (selected as Strike #6 candidate).
   - **Zudilin (2001) `ζ(5), ζ(7), ζ(9), ζ(11)`:** dropped (dominated by third-party Lean repos `mo271/Zeta5` linked in `formal-conjectures` PR #6517 and `gmDevi/zeta-7-21-lean` / `janahesse580-star/odd-zeta-*`, unreplayed by us).

---

## Addendum 5 (2026-12-03T01:32Z, Promo 24 `W29-E2` `Si`/`Cin` Audit & Targeted Prior-Art Check)

Additional dated `2026-12-03` search by `Claude Opus 5.5`:

- **Sine Integral `Si(x)`, Cosine Integral `Cin(x)`, and `(e^α, -Ein(-α), -Ein(α))` algebraic independence (`Round8ExpEinSiCinAlgIndep`, Promo 24):**
  - `algIndep_exp_ein_pair`, `algIndep_cos_si_cin`, `algIndep_sin_si_cin`, `algIndep_si_cin`, `transcendental_siC`, `transcendental_cinC`, `algIndep_cos_si_cin_real`, `algIndep_sin_si_cin_real`, `algIndep_si_cin_real`, `transcendental_siR`, `transcendental_cinR`: **first formalization** (provisional, `LLM-audited` `2026-12-03`, `bearing: none`). Isabelle's `HOL-Probability/Sinc_Integral.thy` defines `Si` and proves analytic properties only, with no transcendence.
  - Overlapping single-`einC` theorems (`algIndep_exp_ein`, `algIndep_exp_ein_real`, `transcendental_einC`, `transcendental_einR`, which coincide with `Round8IteratedExpIntegralAlgIndep.algIndep_iterEin` at `m = 1`): tagged **`routine`** (`bearing: none`).
  - O3 status: `o3_ein_si_cin_zero_algebraic` witnesses `α ≠ 0` necessity; `hα` (`IsAlgebraic ℚ α`) necessity on `(siC, cinC)` is marked `necessity: open`.
- **Additional `2026-12-03` check:** partial scan of `openai/math` (`README`, `lean/` listing, first ~45% of `lean/formalization.yaml`, first ~6% of `CONTENTS.md`) found no hits for Chudnovsky `{π, Γ(1/4)}`, Siegel–Shidlovskii / Bessel `K_λ`, `Si`/`Cin`, Mahler 1932, Ball–Rivoal `finrank`, or Nishioka 1990 (note: remainder of `openai/math` was not cloned/grepped; all provisional rows remain `LLM-audited`).

---

## Addendum 6 (2026-12-03T01:55Z, Promo 25 Strike #5 Siegel 1929 Rational-Parameter `K_λ` Closure)

Based on the dated `2026-12-03` Strike #5 prior-art check in Addendum 4 and the two Promo 25 statement audits by `Claude Opus 5.5` (`w32_k2` and `w32_k3`):

- **Formal Hankel Riccati transcendence at infinity (`Round8RiccatiInfinityTranscendence`, Promo 25):**
  - `riccati_infinity_transcendental`, `riccField_eigen_degree_eq_zero`, `riccField_wronskian_exponent_eq` (all complex `c ∉ 2ℤ`, proving Kolchin/Siegel Riccati non-algebraicity directly via `HahnSeries ℤ ℂ` at `w = 1/z`): **`first formalization` (provisional, `LLM-audited` `2026-12-03`, `bearing: none`)**.
  - O3 status: `o3_riccati_infinity_rational_at_half` witnesses that `c ∉ 2ℤ` fails at `c = 2` (`λ = 1/2`), where `ε - 1/z` is a rational Riccati solution.
- **Siegel (1929) full rational-parameter Bessel theorem (`Round8SiegelKesselRationalParameter`, Promo 25):**
  - `bessel_pair_algIndep` (over `ℂ[z]` for any complex `c ∉ 2ℤ`), `kesselG_algIndep` (over `ℚ[X]`), `siegel_1929_kessel_algIndep`, `transcendental_kesselC_of_isAlgebraic_ne_zero`, `transcendental_kesselDerivC_of_isAlgebraic_ne_zero`, `siegel_1929_besselJ_ratio_transcendental` (transcendence of `J_{λ+1}(α)/J_λ(α)` for all rational `λ ∉ ℤ_{<0} ∪ (ℤ + 1/2)` and nonzero algebraic `α`), `siegel_1929_kessel_real_algIndep`, and `siegel_1929_kessel_quarter_algIndep`: **`first formalization` (provisional, `LLM-audited` `2026-12-03`, `bearing: none`)**.
  - O3 hypothesis coverage:
    * `α ≠ 0`: witnessed by `Round8SiegelKesselRationalParameter.o3_kessel_algIndep_needs_ne_zero`.
    * `¬ ∃ m : ℤ, 2 * lam = 2 * m + 1`: witnessed by `Round8KesselEFunAndOde.o3_kessel_half_algDependent` (and `o3_kessel_half_eq_sinc`, `o3_kessel_half_pythagorean`) at `λ = 1/2`.
    * `∀ n : ℕ, lam ≠ -((n : ℚ) + 1)` (`hlam_neg`): well-definedness guard avoiding poles of `((lam + 1)⋯(lam + n))⁻¹` in `kesselPS`.
    * `IsAlgebraic ℚ α` (`hα`): marked `necessity: open` (analytic existence of a transcendental `α` making `K_λ(α)` algebraic is open/not formalized here).

---

## Addendum 7 (2026-12-03T03:32Z, Promo 28 Strike #6 Power-Diagonal Mahler Algebraic Independence)

Dated `2026-12-03` §6.9 prior-art search and primary-source attribution audit by `Claude Opus 5.5` (file trees of Mathlib HEAD, `TauCetiProject/TauCeti`, `Vilin97/lean-pool`, `google-deepmind/formal-conjectures`, `leanprover/lean-eval`, `rwst/Subspace-Theorems`, web/GitHub/arXiv, and TeX sources of `arXiv:2611.12396` and `arXiv:1005.1216`; Isabelle AFP / Coq via web snippets only):

- **Power-diagonal affine Mahler functional criterion (`Round8MahlerSysAlgDep.mahlerSys_algDep_imp_rational`, Promo 26):**
  - Attribution: Mahler, *Math. Z.* 32 (1930) Satz 1 / Kubota, *Math. Ann.* 227 (1977) Cor. 9 (one-weight-class constant-coefficient form proved here).
  - Classification: **`first formalization` (provisional, `LLM-audited` `2026-12-03`, `bearing: none`)**.
  - O3 status: `hc` (`2 ≤ c`) witnessed by `Round8MahlerUpperAndFamilies.o3_mahlerSys_algDep_needs_c_ge_two`; `hdep` witnessed by `o3_mahlerSys_algDep_needs_dep`; `hd` and `hsys` necessary (witness not compiled).
- **Power-diagonal affine Mahler value algebraic independence & Fredholm families (`Round8MahlerPowerDiagonalAlgIndep`, Promo 28):**
  - `mahler_power_diagonal_algIndep` (attribution: Kubota 1977 *Math. Ann.* 227; special case of Nishioka 1990 / LNM 1631 Thm 4.2.1 — explicitly not general matrix Nishioka 1990), `fredholm_euler_values_algIndep`, `fredholm_derivative_values_algIndep` (termwise differentiated series `f, f', …, f^{(m)}` via Stirling numbers of the second kind), `gap_family_values_algIndep`, `fredholm_odd_family_algIndep`, `fredholm_odd_family_half_algIndep` (attribution: Mahler 1930, *Math. Z.* 32; see also *Math. Ann.* 103; classical inputs, not overlapping the Nov 2026 new relations theorem of `arXiv:2611.12396`): **`first formalization` (provisional, `LLM-audited` `2026-12-03`, `bearing: none`)**.
  - Supporting engine modules (`Round8MahlerDiscEval`, `Round8MahlerAuxAndDeg`, `Round8MahlerOrbitIdealAndBaseChange`, `Round8MahlerOrbitLiouville`, `Round8MahlerGapSeriesNotRational`, `Round8MahlerOrbitNonvanishing`, `Round8MahlerUpperAndFamilies`): **`routine`** (`bearing: none`).
  - O3 hypothesis coverage on `mahler_power_diagonal_algIndep`:
    * `0 < ‖α‖` (`h0`): witnessed by `o3_mahler_power_diagonal_needs_alpha_ne_zero` (with `o3_values_at_zero`).
    * `AlgebraicIndependent (Polynomial ℚ) f` (`hfun`): witnessed by `o3_dependent_pair_mahlerSys` + `o3_mahler_power_diagonal_needs_fun_indep` (with `o3_dependent_pair_values`; orbit non-vanishing failure witnessed by `o3_dependent_pair_orbit` + `o3_dependent_pair_orbit_poly_ne_zero`).
    * `2 ≤ d` (`hd`), `IsAlgebraic ℚ α` (`hα`), `‖α‖ < 1` (`h1`): mathematically necessary, witness not compiled.
    * `2 ≤ c` (`hc`): not mathematically necessary (removable proof artifact: `c = 1` reduces to `c = 2, e = 0`).
- **Strike #7 triage (`2026-12-03`):** Ranked **Number-field ($K$-coefficient) Siegel–Shidlovskii (1959)** #1 (no prior formalization found; `TauCeti` declares `EFunction` definitions with stated goal of Siegel–Shidlovskii / André / Beukers but no theorem yet; pinned Mathlib already provides `NumberField.house.exists_ne_zero_int_vec_house_le`), with **Beukers (2006) *Annals* lifting theorem** via `arXiv:2611.02907` as the top sleeper candidate. Ranked **Fischler–Sprang–Zudilin (2019) / Lai–Yu (2020)** #2 (Mathlib `WeakPNT.lean` already has `ψ ~ x, θ ~ x, π ~ x / log x`). General matrix Nishioka (1990) and Masser (1975) marked `NO-GO` within a single 48 h gate.

## Addendum 8 (2026-12-04T03:00Z, Strikes 7 and 8 prior-art check at round closeout)

Dated search by a fresh `Claude Opus 5.5` subagent during the Round 8 closeout (the brief gave the date as 2026-12-03 local; the search ran around 2026-12-04T02:40Z UTC). It covers Promos 29 to 36 (ledger rows R8.12 and R8.13).

| Item | Verdict |
|---|---|
| Siegel–Shidlovskii over a number field `K` (`Round8NfSiegelShidlovskiiAndMixed` and its engine) | **first formalization** (provisional, `LLM-audited`). No proved prior found. TauCeti Roadmap `TauCetiRoadmap/DiophantineApproximationAndTranscendence/Suggested.lean` (first commit 2026-10-14, last 2026-11-11) states `siegel_shidlovskii` over `ℚ̄` with a `sorry` body. |
| Shidlovskii 1959 equality of transcendence degrees, dependent families (`Round8NfShidlovskiiTrdegAndLifting`, `Round8NfDependentRank`) | **first formalization** (provisional, `LLM-audited`). Same Roadmap `sorry` statement only. |
| Beukers 2006 lifting and linear independence of values (`Round8NfSpecRelPrime`, `Round8NfLiftingK`) | **first formalization** (provisional, `LLM-audited`). The Roadmap states `beukers_refined_siegel_shidlovskii` (homogeneous lifting) with a `sorry` body; no statement of the linear-independence corollary was found. |
| `e^{√2}, e^{√3}, J₀(√5), J₁(√5)` and mixed exp–Bessel families over `K` | **first formalization** (provisional, `LLM-audited`). No prior found. |

**Partial prior that the 2026-12-02 searches missed (relevant also to Addendum 2).** `open-math-agents`, `proofs/Transcendental.transcendental_eulerMascheroniConstant_or_gompertzConstant.lean` (merged 2026-11-28, PR #20884) proves Rivoal 2012 (one of `γ`, Gompertz `δ` is transcendental) with standard axioms only. It runs the Siegel–Shidlovskii method, with its own Siegel lemma and Shidlovskii zero-order lemma, for the single system `(e^{-az} Ein(z)^b)` over `ℚ`. It is one instance, not the general theorem; our Strike 3 rows (general Siegel–Shidlovskii over `ℚ`) stay `first formalization` (provisional) for the general statement, with this file recorded as a partial prior for the method. Not replayed here.

**Other near items.** TauCeti `EFunction/Basic.lean`, `EFunction/Series.lean`, `GFunction.lean` (merged 2026-11-21, PR #42713): definitions and closure properties only; open PR #42548 adds groundwork only. `facebookresearch/atlas-lean` issue #4415 names Siegel–Shidlovskii as planned. `clambro/erdos-270-transcendence` takes Siegel–Shidlovskii and Beukers results as explicit hypotheses (`formalization/FactorialRatio/ExternalTheorems.lean`), not proofs.

**Searched.** Mathlib master (code and PR/issue search: Shidlovskii, Siegel-Shidlovskii, Beukers, IsEFunction, EFunction); TauCeti (file tree, EFunction commit history, PR search); TauCeti Roadmap; `Vilin97/lean-pool`, `leanprover/lean-eval`, `google-deepmind/formal-conjectures` (trees, code search, `Wikipedia/Transcendental.lean`); `facebookresearch/atlas-lean`; `open-math-agents`; GitHub-wide code and PR/issue search; Isabelle AFP number-theory and analysis topic pages (titles); five web searches covering Coq/Rocq and arXiv.

**Not fully searched.** GitHub code search hit rate limits (HTTP 403/429) and missed text that was present in the open-math-agents file, so a zero from code search is weak evidence; atlas-lean and open-math-agents trees were truncated and only partly scanned; HOL Light/HOL4, the Lean Zulip and AFP full texts were not checked.
