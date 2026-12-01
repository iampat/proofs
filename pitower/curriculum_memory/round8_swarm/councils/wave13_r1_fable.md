# Wave 13 Strategy Council, Round 1: Claude Fable 5.2

Written 2026-12-01, blind to Carbon's Round 1 memo (not read). Distance in `Verified/`: unchanged before and after Wave 13, still the Round 2 reduction. Bearing of every Wave 13 file on `⁴π ∉ ℤ`: `none`.

**What I read.** `CLAUDE.md` §0 and §6; `ADMISSION.md`; both Wave 12 Round 2 memos; the route note; in each of the six Lean files the header, imports, declaration list and every headline statement; proof bodies in full for A3 Section 4, B1 Section 4 and `coprime_pair_bivar_gelfond_refutation`, and the B2 and B3 controls. In `Verified/`: `FrozenRound4.SatisfiesBaker`, `SatisfiesLW`, `SatisfiesLWOverQBar`, `complexExpUnit`, `expPoly`, `tijdeman_mult_zero_count_of_injective`, both measure definitions. `INDEX.md` rows for Waves 6 to 13; the Wave 13 rows of `eval_log.jsonl`.
**What I ran.** Plain `lean` (4.36.0) on scratchpad copies of A3, B1 and A2 against the prebuilt `Verified/` oleans (not rebuilt, hashes not compared): exit 0. `#print axioms` on eight headline declarations: the standard three. A `#check` of `satisfiesLWOverQBar_complex` against the unfolded statement, and an `example` casting `BakerN2Prop` to the `n = 2` body of `SatisfiesBaker` with `complexExpUnit`: both elaborate. Two scripts (§2.2), 1 s each.
**What I did not do.** No `lake build`, Gate 5, Gate 6, comparator or CI. I did not compile A1, B2 or B3. I did not read the proof bodies of A3 Sections 1 to 3, A2 Sections 3 to 5 or B3 Parts 1 and 2. I fetched no source: "(rec.)" marks recollection. "Derived here" marks an argument of this session, checked only by the script named beside it.

## 1. Wave 13 audit and Promo 5

Nothing is promoted or called verified before a green draft-mode run URL exists at the promotion commit (§6.8).

| File | Verdict | Condition |
|---|---|---|
| `w13_a3` Lindemann–Weierstrass | **PROMOTE** | Its own module. Tag `re-formalization` (prior: Coq 2017, Isabelle AFP 2021, Mathlib analytic part; rec.) |
| `w13_b1` two-variable barrier | **PROMOTE** after two edits | Rename the coprime-pair theorem; settle the ledger tag (below) |
| `w13_b2` `e` measure | **HOLD** | Implied by B3 at `k = 1`; one generic lemma replaces its lower side |
| `w13_b3` `exp r` and super-Liouville | **MERGE-OR-SPLIT-BEFORE-PROMOTE** | Two modules, named imports, one control replaced |
| `w13_a1` ramp and codimension 3 | **HOLD** in Staging | `hirr` is not proved; a `tool` whose consumer is open |
| `w13_a2` Baker stage 1 | **HOLD** pending Stage 2 | No blocking gap found; one wiring mismatch |

- **A3, loopholes.** None found. The headline unfolds (checked) to: for every `n` and every `ℚ`-independent `a : Fin n → ℂ` with all `a i` algebraic, the family `exp (a i)` is `AlgebraicIndependent` over `algebraicClosure ℚ ℂ`. No bound on `n`, no extra hypothesis, coefficients range over all of `ℚ̄` in `ℂ`. `SatisfiesLW` follows by `restrictScalars`. Both hypotheses have a compiled failing instance: exponents `(1, 2)` and `(1, log 2)`.
- **A3, limits.** Clean-room cannot be established from the file. Its architecture (`Fin`-indexed sums, symmetric `MvPolynomial`) differs from what I recall of the open Mathlib pull request (rec.).
- **B1, barrier.** Quantifier order is right: one pair, then `∀ σ ≥ 1, ∀ E, ∃ C c, ∀ m ≥ 1, ∃ P ≠ 0`. Independence is proved for the same pair. Every `P_m` is a linear polynomial in one variable, `X` at even index and `Y` at odd. So the theorem refutes "one small sequence forces algebraic dependence" and says nothing about families with a zero-free condition. Control 2 shows the alternation is needed.
- **B1, coprime pair.** True as stated, and it is a positive criterion, not a refutation: a relatively prime pair at the same scale with `4σ < E` makes `α` algebraic. The second conjunct follows from the first. The barrier pair cannot feed it: neighbours `altPoly n`, `altPoly (n+1)` are coprime, but the second has size `2^(altExp n + 2)`, outside scale `m`. Rename to `isAlgebraic_of_coprime_pair_small`.
- **B1, tag.** The closed route led to `trdeg ≥ 3` corollaries, never to the target, so I tag it `none`. If the coordinator tags it `barrier`, §6.6 requires a stop/go review before Wave 14 spends. Classical (rec.; source not located): tag `re-formalization` or `routine`.
- **B2 against B3.** B3 proves the `c/(q² log(q+2))` bound for every `exp(1/k)` with witness `1/(192·k)`; at `k = 1` that is `1/192`, larger than B2's `1/240`. `LiouvilleWith 2 x` holds for every irrational `x` (Dirichlet; Mathlib `Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational`), so B2's lower side is not a fact about `e`. B2 stays in `wave13/`.
- **Module `Round8ExpRatIrrationalityExponent`** = B3 Part 1. State the constant `1/(192·k)` in `sharp_exp_inv_nat_rat_approx_log`. Add `liouvilleWith_two_of_irrational` (about 40 lines; not written or compiled by me), then the two-sided statement for every `exp r`, `r ≠ 0` rational.
- **Module `Round8SuperLiouvilleIndependence`** = B3 Part 2. Replace `o3_superLiouville_pair_fails_for_self` (its hypothesis is unused; it holds for every real) by what it was meant to show: `superLiouvilleConst` has no `HasPolyTranscendenceMeasureGenExp`, for any exponents.
- **Both modules.** Replace `import Mathlib` by named imports (no `Verified/` file imports all of Mathlib) and re-check that the statements elaborate to the same terms. Drop "Exact Sharp": the known order for `e` carries a further `log log q` (Davis 1978, rec.), and §6.10 bans the wording.
- **A2, audit.** The chain composes on paper: `exists_baker_aux_coeffs` gives `C`; `baker_extrapolation_step` takes `C_c := C`; `k ≤ 7` reaches `(T, S) = (N⁶, N¹⁰)`; `iteratedDeriv_bakerPhi_eq_zero_of_vanish` and `bakerPhi_zero_zero_eq_expPoly` give the shape of the Tijdeman bound. Minor: a sum over `Fin × Fin` against `Fin k`; the corollary is stated in `ℂ`; one `ring` prints "Try this: ring_nf"; the core carries `β₀ ≠ 0` and `β₁ ∉ ℚ`, which the analytic argument does not use.
- **A2, mismatch.** `FrozenRound4.SatisfiesBaker` quantifies over every `n`. `BakerN2Prop` is its `n = 2` instance. Stage 2 cannot deliver `SatisfiesBaker ℂ complexExpUnit`.
- **A1.** The three statements I read (`sum_jet_orders_le_bezout`, `weighted_estimate_of_chain`, `o3_trivial_stabilizer_obstruction`) match the note's table, including the extra hypothesis `hne` of control 2. Reopen only under the triggers of §2.1.
- **Log entries.** `eval_log.jsonl` files A3, B1, B2, B3 under bucket 2 with `decoy_broken` entries that are O3 hypothesis controls or, for B1, the refuted criterion. None is a Part I decoy (`t_N`, `E_(α)`, the Lock models). Under pinned Part I §4 none of the six is Bucket 2. My PROMOTE verdicts rest only on the owner's hybrid rule of 2026-12-01T11:51Z (Approach 3 pillars) and the Promo 1 to 4 precedent. Promote them as rows tagged `none`, and correct the entries.
- **Open from Council 12.** The weakening chain (`weakening_diamond_tet4_pi`, both Lock 1 audits) was my slot 6 and did not run. It is in neither `Verified/` nor `Staging/` (grep). It is the only Round 8 item I know with bearing `reduction`. See slot 5.

## 2. Approach 2

### 2.1 Route note: release the Lean slot, and run no script yet
- The note is accurate about its limits. The wall (O-4) is a missing library, degrees of components and lengths of primary components, not one lemma. Bearing is `none`: the Lock 1 models satisfy Five Exponentials.
- **`ℂ(X₀)` (argued here, not checked).** Each grid point lies in its own fibre `X₀ = const`. Base change to `ℂ(X₀)` discards every such fibre, and `D_W` differentiates in `X₀`, so jet conditions at grid points cannot be stated there. Eliminating the torus variables down to `ℂ[X₀]` keeps the points, but then root multiplicity of the resultant must be compared with intersection multiplicity, and a nonzero resultant is the same non-zero-divisor condition.
- **Laurent localization** removes components off the torus only (O-1). The chain form of `sum_jet_orders_le_bezout` already allows that. The O-2 components pass through grid points.
- **Re-entry.** A written proof of §6 of the note that uses only associated primes, `IsLasker` and Krull height, attacked by a different model before any Lean (§6.11); or the quoted lemma chain of Philippon 1986 showing which multiplicity facts it uses (a source-fetch task for Argon).

### 2.2 Attacks for Wave 14
A2-1 and A2-2 are known mathematics; the risk is in the formalization.
- **A2-1, Baker for every number of logarithms, Stage 1 (Track A, nominal).** Goal: `SatisfiesBaker ℂ complexExpUnit`. The Wave 13 template extends: for `ν` logarithms take `(L₀, L, T, S₀) = (N^(2ν+3), N^(2ν), 2^(2ν²)·N^(2ν+2), N²)` and `2ν²` halving steps. Script (exponent bookkeeping, `ν = 2..6`): Siegel margin one power of `N`, every step gains, the final zero count beats the Tijdeman bound; `ν = 2` returns `(7, 4, 6, 2)` and 8 steps, the Wave 13 values. The final step is again the one-variable Tijdeman count, and only `ℚ`-independence is used, so no case split on the coefficients. Derived here. Odds (guess): Stage 1 in one wave 45%; closed by 2026-12-08, 35%. The Lock models satisfy `SatisfiesBaker` (`BarrierModelsSatisfyAil`).
- **A2-2, Popken–Mahler measure for `e` at fixed degree (Track B, nominal).** Goal: for every `n ≥ 1` and `ε > 0`, `|R(e)| ≥ c·H(R)^(−n−ε)` for nonzero `R ∈ ℤ[X]` of degree at most `n` (Popken 1929, Mahler 1932; rec.). Every `e` measure in `Verified/` is quasi-polynomial in `H` at fixed degree, so `w_n(e) < ∞` is not certified for `n ≥ 2`. Unlock: `e` is algebraically independent of every Mathlib `Liouville` number (B3 needs super-Liouville), and Mahler-class certification can restart.
- **A2-2, plan (derived here).** Hermite's identity through Mathlib `Polynomial.sumIDeriv`. Take `f_j = (x(x−1)⋯(x−n))^m/(x−j)` and `F_j = Σ_i f_j^(i)`. The matrix `F_j(k)/(m−1) factorial` is integral and, modulo `m`, diagonal with entries `∏_{l≠j}(j−l)^m`. Its determinant is nonzero whenever `m` is coprime to `n factorial`; no prime is needed, so `m` stays within `n factorial` of the optimum. Script (exact, `n = 2, 3`, `m ≤ 35`): the congruence holds in all 13 cases; the determinant is nonzero modulo `m` in all 9 coprime cases; the argument fails at `m = 4` and at `(n, m) = (3, 9)`, as it should.
- **A2-2, analytic half (derived here; no script covers it).** `F_j(0)·e^k − F_j(k) = e^k·∫₀^k e^(−x) f_j(x) dx`, of size at most `c₁^m`. For `R = Σ a_k X^k` some `j` has `Σ a_k F_j(k) ≠ 0`, an integer divisible by `(m−1) factorial`. So `|F_j(0)|·|R(e)| ≥ (m−1) factorial − (n+1)·H·c₁^m`, with `|F_j(0)| ≤ c₂^m·(m factorial)^(n+1)`. The least admissible `m` with `(m−1) factorial ≥ 2(n+1)·H·c₁^m` gives `|R(e)| ≥ H^(−n − C/log log H)` for large `H`; small `H` uses the transcendence of `e`. The exponent `n` is unchecked. Odds (guess): one wave 40%.
- **A2-3, crux block (Tracks A and B, no Lean).** §6.2 and §6.11 put the crux first; Waves 12 and 13 funded no slot on it. I have no mechanism to offer; nine seeds died in Wave 12. One bounded slot: three one-page cards, each from its own fresh prompt and blind to the others, under lenses the coordinator confirms are absent from L1 to L12 and from the Wave 12 list, each with a first lemma false at `t_N`, at `E_(α)` and in the rank-3 Lock 1 model. The council breaks them. The cards come from one model family, so the block meets §6.11 on blindness and lenses but not on family spread. Expected outcome: no survivor. If three unused lenses cannot be named, do not launch it, and say so in the report.
- **Not recommended.** A two-variable Philippon criterion: its consumers are `trdeg ≥ 3` corollaries, banned by both lists, and its dimension-0 step is the B1 coprime-pair theorem. Schneider–Lang: no consumer here, since Hermite–Lindemann and Gel'fond–Schneider are in `Verified/`.
- **Goal distance.** A2-1, A2-2 and all of §3 leave it unchanged. Each holds in the countermodels or does not concern them.

## 3. Approach 3

### 3.1 `W14-A2`: finish two-logarithm Baker
1. `baker_vanish_final`: from `exists_baker_aux_coeffs` (constant `C`) and `baker_extrapolation_step` with `C_c := C`, by induction on `k ≤ 8`: `bakerDerivVal … = 0` for `m₁ + m₂ < bakerT N 8`, `s < bakerS N 8`, all large `N`.
2. `baker_n2_inhom_irrational_core : BakerN2InhomIrrationalCore`, by `tijdeman_mult_zero_count_of_injective` with `Z = {0, …, N¹⁰ − 1}`, `mult = N⁶`, `r = N¹⁰`, `Ω = N⁴(‖λ₁‖ + ‖λ₂‖)`, `d = N⁷`. Needed: reindex `Fin × Fin` by `finProdFinEquiv`; injectivity of `(l₁, l₂) ↦ l₁λ₁ + l₂λ₂` from `ℚ`-independence; a nonzero coefficient polynomial from `∃ l₀ l₁ l₂, c ≠ 0`.
3. Count: `N¹⁶ > (log 5/log 2)(N⁴+1)²(N⁷+1) + (6/log 2)·N¹⁴·Λ` for large `N`. Script: ratio 31 at `N = 100`, `Λ = 10`. Prove it as a lemma before step 2.
4. `baker_n2 : BakerN2Prop` and `Transcendental ℚ (Real.pi + Real.log 2)` in `ℝ` (transfer as in A3 control 2).
5. Wiring: `satisfiesBaker_complex_of_le_two`, the body of `SatisfiesBaker ℂ complexExpUnit` for `n ≤ 2` (`n = 1` from `HermiteLindemann`; `n = 2` is definitional, checked). Do not claim `SatisfiesBaker`.
6. Cap 450 new lines. Keep both Wave 13 controls; add none. Promote one module when it closes, unless A2-1 closes first.

### 3.2 Other pillars
- **Irrationality exponent of `exp r`** (slot 4): the split of §1 with the generic lower side. Extraction and about 300 new lines.
- **Weakening chain** (slot 5): extraction; the one row with bearing `reduction`.
- **`(ℂ, exp)` instance table** (reserve, about 150 lines): `SatisfiesGelfondSchneider`, `SatisfiesSixExp`, Lindemann–Weierstrass and Baker for `n ≤ 2`, wired from existing theorems and set beside the Lock-model instances. This is the decoy test of §6.3 as one Lean file. I did not check that `SixExponentials.t1_4a` has the needed shape.
- **Banned for Wave 14.** Further `exp(a/b)` constants; further `trdeg ≥ 3` families; super-Liouville instances for new constants; a three-logarithm special case; corollary files for Lindemann–Weierstrass.

## 4. Heavyweight escalation: NO
- No blocking problem of the kind the rule names. Stage 2 composes from proved signatures. A2-1 and A2-2 are known proofs whose risk is volume and bookkeeping, which fits Orch-Neon (slots 1 and 3).
- The Wave 13 escalation met its gate and ended at a missing library, not at a lemma. A second one on the same wall would not close the frozen target inside this round.
- No crux mechanism exists for a heavyweight worker to execute. Fable quota is unknown to me; council rounds and the §6.7 case for stopping come first.
- **Triggers for a later YES:** a slot 6 card survives its breakers and needs its first lemma proved; or slot 1 or 3 fails twice on one named lemma (deadlock log).

## 5. Wave 14 slate

| Slot | Track | Approach | Model | Pinned headline | Cap | Gate |
|---|---|---|---|---|---:|---|
| 1 `W14-A1` | A, nominal | 2 | `gemini-pro-orchestrator-neon` | `bakerPhiN`, `iteratedDeriv_bakerPhiN_diagonal`, `exists_baker_aux_coeffs_n`, `baker_extrapolation_step_n` for `ν` logarithms, parameters of §2.2; no final theorem this wave | 1,200 | All four signatures elaborate first. Positive control: `ν = 2` returns `(7, 4, 6, 2)` and 8 steps |
| 2 `W14-A2` | A, nominal | 3 | `gemini-pro-orchestrator-argon` (fully specified in §3.1); fallback Orch-Neon | §3.1 items 1 to 5 | 450 new | Count lemma first; both Wave 13 controls kept |
| 3 `W14-B1` | B, nominal | 2 | `gemini-pro-orchestrator-neon` | `popken_mahler_exp_one`: `∀ n ≥ 1, ∀ ε > 0, ∃ c > 0, ∀ R : Polynomial ℤ, R ≠ 0 → R.natDegree ≤ n → c * (polyNorm R : ℝ) ^ (-((n : ℝ) + ε)) ≤ \|Polynomial.aeval (Real.exp 1) R\|`; one corollary: `Liouville x` gives `(Real.exp 1, x)` algebraically independent. Fallback headline: any finite exponent `w(n)` | 1,200 | Script for `n ≤ 3` and for the size bounds before Lean; determinant lemma first. Controls: the bound fails at `√2` (`R = X² − 2`); the congruence step fails at `m = 4` |
| 4 `W14-B2` | B, nominal | 3 | `gemini-4-hydrogen` | The two B3-derived modules of §1 | 300 new | Elaborated statements unchanged after the import change |
| 5 `W14-A3` | A | extraction | `gemini-4-hydrogen` | From `wave4/w4_a2`: `weakening_diamond_tet4_pi`, `lock1_t42_kills_lattice_without_pureRelativeStep`, `lock1_degenerate_kills_pureRelativeStep_alone` (names confirmed by grep; statements not re-read this session) as one module, tag `restatement (conditional)` | 900 | Statements unchanged from `wave4`; no distance wording |
| 6 `W14-AB` | A and B | 2, no Lean | `gemini-pro-orchestrator-neon`, three separate prompts | Three crux cards (§2.2, A2-3), one per prompt | 1 page each | First lemma false at `t_N`, `E_(α)` and the rank-3 Lock 1 model |

- **Brief rules.** The five rules of Council 12 stand. Add: caps count bytes as well as lines (B1 holds 84 kB in 990 lines, B3 95 kB in 1,120); no `import Mathlib`; no superlatives in docstrings. Argon's profile excludes hard mathematics (§6.12): slot 2 is a specified composition, which is why it can go there.
- **For Round 2, Carbon to confirm or dispute:** B2 held and B3 split; B1 tagged `none`; the `hirr` slot released; Baker wiring limited to `n ≤ 2` this wave; escalation NO; slot 6 launched or dropped.
- **For the owner.** (1) Council 12's question is still open: does the promoted chain count as distance movement under §6.6. (2) Wave 14 as proposed is library work except slots 5 and 6. §6.5 caps `none` rows at 10% of a round's compute; the hybrid rule of 2026-12-01T11:51Z overrides that only if the owner says so. (3) Pinned Part I §4 allows promotion only on distance movement or a broken Part I decoy; does the hybrid rule authorise promoting library pillars tagged `none`, as Promo 1 to 4 already did.
