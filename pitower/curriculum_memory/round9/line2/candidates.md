# Round 9, Line 2: candidates R' that weaken the pure step (P)

Author: Claude Opus 5.5 (Line 2 research seat), 2026-12-06. Brief: `../briefs/line2_weaken_pure_step.md`.

Evidence classes: every statement below is `LLM-audited (unrefereed)` unless its row names a kernel check (Lean) or the scan (certified computation, with the limits stated under "Checks run").

## Summary

1. No R' of the intended kind exists in the stated form. The §3 trichotomy covers every R' that is a property of the tower structure up to height 4. Each such R' with R → R' → target falls into one of three cases: (a) it implies (P); (b) it holds in some exponential field with ⁴π = N; (c) it reads the value of ⁴π, which is the crux restated. Statements that use the tower above height 4 are rows C12 and C14.
2. The four literal goal conditions are met by trivial statements. "⁴π is transcendental" (C10) meets all four, with kernel checks: R → R' since Round 2, and the M1 and M2 failures in `Staging/Round9Line2.lean`. So do the target itself (C11) and the disjunction "⁴π transcendental, or π and ⁵π algebraically independent" (C12).
3. These are not claimed as movement. They are hypothesis laundering (§1.4). §4 proposes a clause for the owner.
4. Lemma 2 (paper proof; no exception among 6,521 scanned subspaces): under R, the subspaces with δ = 0 are exactly the tower flag. So no relative-step version of (P), at another subspace or another pair of heights, is both implied by R and weaker than (P). Absolute atoms on other subspaces (C9) do pass literally, and they reduce to C10.
5. Status: `LLM-audited`, except the Lean rows and the scan. Lemma 3 (free completion) most needs an outside reader.

## 1. Notation and three facts used throughout

- **Tuple.** x0 = iπ, x1 = log π, x2 = π log π, x3 = ²π log π, x4 = ³π log π.
- **Values.** w_k = E(x_k), so (w0, …, w4) = (−1, π, ²π, ³π, ⁴π).
- **Flag.** V_k = span_ℚ(x0, …, x_k) for k = 0, …, 4. F_k = ℚ(V_k ∪ E(V_k)), and acl means algebraic closure over ℚ.
- **Predimension.** δ(W) = trdeg ℚ(W ∪ E W) − dim_ℚ W, and δ(W/W') = δ(W) − δ(W').
- **Steps.** S_k means δ(V_{k+1}/V_k) ≥ 0. The pure step (P) is S_3.
- **Round 2 reduction R.** ℚ-linear independence of 1, π, ²π, ³π, together with Schanuel at (x0, …, x4).
  - R is equivalent to "π, log π, ²π, ³π, ⁴π are algebraically independent", because F_4 = ℚ(i, π, log π, ²π, ³π, ⁴π).
  - Call this configuration **G**. Under R every atom below takes its value in G.
- **Models.** M1 is `lock1_t42_kills_lattice_without_pureRelativeStep`. M2 is `lock1_degenerate_kills_pureRelativeStep_alone`. Both are in `Verified/Round8Tet4WeakeningChain.lean`, and both have ⁴π_K = N.

### Fact 1: the conjunct-wise decoy test depends on syntax

- **Condition 4 is nearly automatic.** M1 and M2 both satisfy ⁴π_K = N. So a single statement R' whose proof of R' → target is exponential-field algebra is false in both models.
- **The conjunct-wise test can be evaded or forced by rewriting.**
  - It can be evaded: write R' as one formula.
  - It can be forced on any R': take a sentence σ that is true in M1 and false in M2. Then R' ≡ (R' ∨ σ) ∧ (R' ∨ ¬σ). The first conjunct holds in M1 and the second holds in M2.
- **What I did instead.** The test means something only for a fixed vocabulary of atoms. I use the canonical one, the step decomposition of Fact 2, and report hidden conjuncts in that vocabulary.

### Fact 2: step lemma (paper proof, valid in every exponential field with a tower configuration)

- **Each step adds at most one value.**
  - For k ≥ 1, x_{k+1} = w_k · x1 already lies in F_k, so F_{k+1} = F_k(w_{k+1}).
  - For k = 0, π = (iπ)/i is algebraic over F_0, so F_1 ⊆ acl F_0(x1).
  - Hence trdeg rises by at most 1 at each step.
  - At k = 0 the new element is x1 = log π, not the value w1 = π, which is always algebraic over F_0. The table below reads "w_{k+1}" as x1 for that step: S_0 holds exactly when log π ∉ acl ℚ(π).
  - δ(V0) = trdeg ℚ(iπ) − 1 = 0 uses the transcendence of π (Lindemann on ℂ; `Transcendental ℚ π_K` in both models).
- **If x_{k+1} ∈ V_k, then w_{k+1} ∈ acl F_k.** The value is a product of rational powers of E-values of a basis of V_k.
- **Consequence.** δ(V_{k+1}/V_k) ∈ {−1, 0} in every model. Each step is in exactly one of three states:

| State | Meaning | δ of the step |
|---|---|---|
| D (degenerate) | x_{k+1} ∈ V_k | 0 |
| G (generic) | x_{k+1} ∉ V_k and w_{k+1} ∉ acl F_k | 0 |
| A (algebraic) | x_{k+1} ∉ V_k and w_{k+1} ∈ acl F_k | −1 |

- **The step sequences (S_0, S_1, S_2, S_3)** are confirmed by the scan's flag rows:

| Configuration | δ(V0), …, δ(V4) | Steps |
|---|---|---|
| G | (0, 0, 0, 0, 0) | G G G G |
| M1 | (0, 0, 0, 0, −1) | G G G A |
| M2 | (0, 0, −1, −2, −2) | G A A D |

- **Corollaries.**
  - δ(V4/V_j) ≥ 0 is equivalent to S_j ∧ … ∧ S_3.
  - δ(V4) ≥ 0 is equivalent to S_0 ∧ S_1 ∧ S_2 ∧ S_3, given δ(V0) = 0.
  - (P) is equivalent to (x4 ∈ V3) ∨ (⁴π ∉ acl F_3).
- **Mismatch with the spec, to report.** Spec §2 says both models have Schanuel defect 1. M2 as constructed in Lean has δ(V3) = −2: trdeg 2 (ℓ and w₂ are generic, π and w₃ lie in ℚ(w₂)) against dimension 4 (`hrank3`). Its theorem does not export `SatisfiesSchanuelDefectSubspace K E 1`. So M2 has defect at least 2. M1 has defect 1, which is exported.

### Fact 3 (Lemma 2): the strong subspaces of G are the flag (paper proof, plus the scan)

- **Statement.** In G, δ(W) ≥ 0 for every ℚ-subspace W ⊆ V4. Equality holds exactly when W is 0, V0, V1, V2, V3 or V4.
- **Proof, by induction on the least k with W ⊆ V_k.**
  - Pick v = y + x_k in W with y ∈ V_{k−1}, and set W0 = W ∩ V_{k−1}.
  - For k ≥ 2, w_k is transcendental over acl ℚ(i, π, ℓ, w₂, …, w_{k−1}), and it enters F(W) only through E(v) = E(y)·w_k.
  - Hence δ(W) = δ(W0) + [v ∉ acl F(W0)].
  - By induction, δ(W0) = 0 only when W0 = V_j. When j < k − 1, v contains w_{k−1}·ℓ, which is transcendental over F(V_j), so δ(W) ≥ 1. When j = k − 1, W = V_k.
  - The case k ≤ 1 is checked by hand: the lines span(ℓ + q·iπ) have δ = 1.
- **Scan.** Among 6,521 subspaces it found no δ_G < 0 and no δ_G = 0 off the flag (§6).
- **The same scan for M1.** δ_M1(W) ≥ 0 for every W ≠ V4, as `hpred` requires. 2,387 of the R-implied atoms "δ(W) ≥ δ_G(W)" fail in M1. None of them lies inside V3, and every one of them also fails in M2.

## 2. Candidate table

Column key:
- **R→R'**: does the Round 2 reduction imply R'?
- **R'→T**: does R' imply the target?
- **⇒ R?**: is R' known to imply R?
- **Drops (P)?**: does R' avoid implying (P)? Here "implies (P)" means in every exponential field (abstractly).

| # | Candidate R' | M1 | M2 | R→R' | R'→T | ⇒ R? | Drops (P)? | Verdict |
|---|---|---|---|---|---|---|---|---|
| C1 | (P) = S_3 (reference) | false | **true** | Lean (R8) | no, alone | no | n/a | decoy (Round 8) |
| C2 | H_min = (P) ∧ (C) (reference) | false | false | Lean (R8) | Lean (R8) | no | no | conjuncts true in M2 and M1; decoy (Round 8) |
| C3 | δ(V4) ≥ 0 (`PiTowerSubspaceSchanuel4`) | false | false | Lean (R8) | Lean (R8 chain) | Round 8 ledger says yes on ℂ (not rechecked here) | no: it is S_0 ∧ … ∧ S_3 | not a weakening. Hidden conjuncts S_0–S_2 are true in M1 and S_3 is true in M2 |
| C4 | δ(V4/V_j) ≥ 0 for j = 0, 1, 2 (other pairs of heights with top 4) | false | false | yes (paper: δ_G = 0 on the flag) | for j = 2, only with a dimension clause (paper) | no | **no**: it is S_j ∧ … ∧ S_3, which contains (P) | strengthening of (P), with hidden conjuncts true in M1 (S_j…S_2) and M2 (S_3) |
| C5 | S_k for k = 0, 1, 2 (lower pairs of heights) | **true** | S_0 true; S_1 and S_2 false | yes | no | no | yes | dropped: true in M1 |
| C6 | δ(V5/V4) ≥ 0 (step to height 5, x5 = ⁴π log π) | **true** (x5 = N·ℓ ∈ V4, state D) | **true** (same) | no (R says nothing about ⁵π) | no | no | yes | dropped |
| C7 | δ(V4/W') ≥ 0 for a hyperplane W' ≠ V3 (e.g. drop iπ, log π, x2 or x3) | false | varies | **no**: δ_G(W') ≥ 1 by Lemma 2, so the step is −1 under R. Dropping iπ gives −1 in every model, so it is false in ℂ | — | — | — | dropped: not implied by R (false under R) |
| C8a | Schanuel δ ≥ 0 on the tuple without iπ, W' = ℓ·span(1, π, ²π, ³π) | **true** (`ExpFieldSchanuelLe K E 4` holds in M1) | false | yes | no | no | yes | dropped: true in M1 |
| C8b | Same tuple with surplus 1: δ(W') ≥ 1 | false | false | Lean (via C3) | Lean (via C3) | as C3 | **no** | F(W') has the same trdeg as F_4, and dim W' = dim V4 − 1, so δ(W') = δ(V4) + 1. This row is C3 (S_0 ∧ … ∧ S_3) and gets C3's verdict. It is equivalent to R only when dim W' = 4, which is open on ℂ |
| C8c | Relative step without iπ: δ(W'_4/W'_3) ≥ 0 | false | **true** | yes | no | no | no: equal to (P), since iπ adds 1 to both dimensions and 0 to both trdegs | same as (P) |
| C9 | Absolute atoms δ(W) ≥ δ_G(W) with W ⊄ V3 and W ≠ V4. Example: W = span(x4), i.e. "³π log π and ⁴π are algebraically independent" | false (scan, all 2,387) | false (scan, all) | yes (paper; G-values) | yes (paper: ⁴π = N gives trdeg ≤ 1) | no | yes (paper: take ⁴π = π + 1) | splits into a hidden conjunct "x4 is transcendental", true in M1 and M2, and the core "⁴π ∉ acl ℚ(x4)", which is C10 with K = ℚ(x4) |
| C10 | P_K: "⁴π ∉ acl K" for ℚ ⊆ K ⊆ F_3. At K = ℚ: **"⁴π is transcendental"** | false (Lean) | false (Lean) | **Lean** (Round 2, `linIndep_tet3_and_step5_implies_transcendental_tet4`) | **Lean** | no | yes when acl K ≠ acl F_3 (paper: a model with x4 ∉ V3 and ⁴π ∈ F_3 ∖ acl K). When acl K = acl F_3 it implies (P) | **meets all four literal conditions.** It is the target strengthened, and its failure in M1 and M2 is carried by ⁴π = N itself: hypothesis laundering (§1.4). Not claimed |
| C11 | The target itself, "⁴π ∉ ℤ" | false | false | Lean (Round 2) | trivial | no | yes | meets all four literal conditions; shows that the conditions are degenerate |
| C12 | Disjunctions D1 ∨ D2 with each disjunct false in M1 and M2. Only the disjunction need follow from R. Example: P_ℚ ∨ AlgIndep(π, ⁵π), or R ∨ AlgIndep(π, ⁵π) | false (⁴π_K = N, ⁵π_K = π_K^N) | false (same) | yes (from the first disjunct: Round 2 Lean) | yes (each disjunct: Round 2 Lean, including `tet4_not_int_of_algIndep_pi_tet5`) | no | yes (neither disjunct implies (P)) | **meets all four literal conditions.** Each disjunct reads ⁴π, the second through ⁵π = π^{⁴π}, which collapses to π^N when ⁴π = N: the crux relation one level up. Flagged like C10, not claimed. Disjunctions built only from height-4 atoms do collapse; for example ((P) ∧ L3) ∨ P_ℚ ≡ P_ℚ |
| C13 | Analytic size or growth conditions (on ⁴π, or on the lower tower) | not expressible | not expressible | qualitative forms on ⁴π (for example sin(π·⁴π) ≠ 0) are equivalent to T. Quantitative forms (a measure, or a size bound): no derivation from R is known, because R is qualitative (Liouville numbers show that transcendence is compatible with an infinite irrationality measure) | — | — | — | condition 4 cannot be evaluated ("not expressible", which is not "false"). The candidate is either the target restated or not implied by R |
| C14 | AlgIndep(π, ⁵π) (Round 2 Downgrade #2) | false (⁵π_K = π^N) | false | **no** (R says nothing about ⁵π) | Lean (Round 2) | no | yes | dropped as a standalone R': condition 1 fails. It still passes as a disjunct (C12) |

Every row was first model-checked on paper from the Lean constructions. C9 and C10 were also checked against the scan.

## 3. Why every candidate fails: the trichotomy (paper proof, `LLM-audited`)

**Setting.** A tower configuration c in an exponential field has:
- a lower part λ(c), the partial exponential structure on V3 with its values (i, π, log π, ²π, ³π);
- two bits: τ(c) = [x4 ∈ V3] and α(c) = [⁴π ∈ acl F_3].

**Definition.** R' is *step-invariant* if R'(c) depends only on (λ(c), τ(c), α(c)). In other words, R' does not ask which element of acl F_3 the value ⁴π is.

**Lemma 3 (re-specialisation).** Let c be any configuration with τ = 0 and α = 1, and let N ≥ 2. Then there is a configuration c' with the same lower part, τ = 0, and ⁴π_{c'} = N.
- Proof sketch: V3 ⊕ ℚx4 with E(x4) := N is a partial exponential field. Complete it freely, as `exists_ela_model_from_seed` does for M2. Then x4 stays independent of V3, and E(x4) = N.

**Scope.** R' is a property of the tower structure up to height 4: the partial exponential structure on V4 with its values w0, …, w4. Statements that use data above height 4 (⁵π and beyond) or outside the tower are not covered. When ⁴π = N, the height-5 data collapses (x5 = N·log π ∈ V4 and ⁵π = π^N), so such statements again read ⁴π. They are rows C12 and C14, flagged by hand.

**Theorem (trichotomy).** Every statement R' in this scope with R → R' and R' → target falls into one of three cases.

- **(a) R' is step-invariant and implies (P) in every model.** Then it is not a weakening of (P). Examples: C3, C4, C8c, and H_min's first conjunct.
- **(b) R' is step-invariant and does not imply (P) in every model.**
  - Take a model c of R' ∧ ¬(P). Then τ = 0 and α = 1.
  - By Lemma 3 there is c' with ⁴π = N and the same lower part. By invariance, R' holds in c'.
  - So R' holds in an exponential field with ⁴π = N. That field is a third countermodel M3(R'), and R' is a decoy under §6.3 even when it is false in M1 and M2.
  - Its implication R' → target can be proved only with the analysis of ℂ. That proof is the crux restricted to the lower configurations allowed by R': a Line 1 card, not a Line 2 reduction.
- **(c) R' is not step-invariant.**
  - Then R' separates some value ⁴π ∈ acl F_3 from another. Since R' → target, it rejects every integer value.
  - Within the predimension and transcendence-degree vocabulary, each such atom reduces to P_K = "⁴π ∉ acl K" for a field K ⊊ F_3, after splitting off hidden conjuncts that hold in M1 and M2. The reduction:
    - On the stratum where the lower part is generic, an atom at W ⊄ V3 says E(y)·⁴π ∉ acl K_W, where K_W = ℚ(W ∪ E(W ∩ V3)) and v = y + x4 ∈ W.
    - The atom fails in M1 exactly when E(y) ∈ acl K_W. In that case it is P_{K_W}.
  - Outside the vocabulary, case (c) contains "⁴π ∉ ℤ", "⁴π ∉ ℚ" and "⁴π ∉ ℚ̄", and every analytic condition on the size of ⁴π.
  - These are statements about the single number ⁴π = exp(³π log π). Their failure in every countermodel is the relation ³π log π = log N that the crux must exclude. They are the crux restated, ordered by strength:

    (⁴π ∉ acl F_3) ⇒ P_K ⇒ (⁴π transcendental) ⇒ (⁴π ∉ ℤ).

**Conclusion.** Within the scope above, no R' exists whose separation from the countermodels is carried by something other than the value of ⁴π (case c), that does not imply (P) (case a), and that holds in no exponential field with ⁴π = N (case b). The re-entry trigger of the Round 8 Opus case therefore cannot be met by a reduction. It can be met only by an analytic argument, which is Line 1.

## 4. Note for the coordinator (not a claim)

- **The rule as written can be met trivially.** Spec §2 item 1 and CLAUDE.md §6 count R → R' → T with R' "not known to imply R" as movement. Row C10 shows that "⁴π is transcendental" meets this, together with the decoy test against M1 and M2. Its implications have been kernel-checked since Round 2 and were never counted. Row C11 shows the same for the target.
- **Proposed clause.** R' counts only if it is step-invariant at the top step (§3): its truth does not depend on which element algebraic over ℚ(π, log π, ²π, ³π) the value ⁴π is. In addition, R' must hold in no exponential field with ⁴π = N. This is case (b), and it replaces "false in M1 and M2".
- **Under this clause, Line 2 is closed by §3 case (a).** That conclusion is `LLM-audited`. Lemma 3, the free completion, is the step that most needs an outside reader.

## 5. Lean file

`pitower/formal_lean/PiTower/Staging/Round9Line2.lean` makes row C10 at K = ℚ checkable. It contains short wrappers of existing theorems and is labelled `routine`, bearing `none`.

| Theorem | Content |
|---|---|
| `round2_implies_tet4_transcendental` | condition 1. Cites the Round 2 theorem |
| `tet4_transcendental_implies_not_int` | condition 2 |
| `not_transcendental_intCast` | helper |
| `m1_kills_tet4_transcendental` | condition 4 in M1. The pure step fails and E(w₃ℓ) = N is not transcendental |
| `m2_kills_tet4_transcendental` | condition 4 in M2. The pure step holds and E(w₃ℓ) = N is not transcendental |

Output of the fast check (`.venv/bin/python scripts/fast_staging_check.py formal_lean/PiTower/Staging/Round9Line2.lean`, run from `pitower/`):

```
[PASS] .../formal_lean/PiTower/Staging/Round9Line2.lean (17386.9 ms, theorems=5)
```

The JSON run (`scratch/fast_check_round9line2.json`) reports `ok: true` with no forbidden tokens. All 5 theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

None of the following is in Lean: the step lemma (Fact 2), Lemma 2, Lemma 3, the trichotomy, or the non-implications (P_K does not imply (P), and C9 does not imply (P)).

## 6. Checks run

1. **Fast staging check** on `Staging/Round9Line2.lean`: passed, twice (plain and `--json`).
   - This is not Gates 1–6. No `lake build`, no Gate 5 replay and no CI were run.
2. **Scan** `scratch/subspace_atoms.py`, run with `.venv/bin/python -I subspace_atoms.py 3000`. Output is in `scratch/scan_3000.txt`.
   - Method: for 6,521 ℚ-subspaces W ⊆ V4, it computes δ(W) in G, M1 and M2. The subspaces are: the flag, all coordinate subspaces, all lines and pairs with coefficients in {−1, 0, 1}, and random triples and quadruples.
   - trdeg is the rank of the Jacobian of {v·x, dlog E(v)}, computed in exact arithmetic over ℚ(i) at two random rational points, taking the larger rank.
   - Limits:
     - Rank at a point is a certified lower bound on the transcendence degree. Equality holds generically and is not certified.
     - The upper bounds used (δ = 0 on the flag) are immediate from counting generators.
     - So the results "no δ_G = 0 off the flag" and "δ_M1 ≥ 0 off V4" are certified.
     - The result "δ_M1 < δ_G" (2,387 atoms that fail in M1) uses an M1 rank that is only a lower bound, and the same holds for "these atoms also fail in M2". These are high-probability results, not certified ones.
3. **Paper model checks** of every row against the Lean constructions of M1 and M2.

What was not done: no outside reader, no literature search, no Lean for the paper lemmas, no git.

Files touched, checked with `find -newer` against the brief because git is forbidden:
- Written by me: `formal_lean/PiTower/Staging/Round9Line2.lean`, this file, and `scratch/` (`subspace_atoms.py`, `scan_3000.txt`, `fast_check_round9line2.json`).
- Newer files I did not write, presumably from other seats: `ADMISSION.md`, `purposes_round9.md`, `curriculum_memory/round9/INDEX.md`, `briefs/move1_decider.md`, `opus/move1_strategy.md`.
- I read `purposes_round9.md` early in this session; it has changed since.
- I listed the names in `curriculum_memory/round9/` once and read nothing outside `briefs/` and `line2/`.
