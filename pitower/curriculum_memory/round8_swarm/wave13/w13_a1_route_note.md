# W13-A1 route note: Five Exponentials, codimension 2 → 4 on `𝔾_a × 𝔾_m³`

Written 2026-12-01 by the Wave 13 slot 1 worker (Claude Fable 5.2). Companion file: `w13_a1_five_exp_ramp_and_codim3.lean` (869 lines, namespace `PiTower.Staging.W13A1FiveExpRampCodim3`).

**Distance.** Unchanged before and after. Bearing on `⁴π ∉ ℤ`: `none`. For the frozen `T_R5_five_exponentials`: `tool`; the residual hypothesis `hirr` is **not** proved.

**Verdict on step (3).** Not closed in this session. Lemma 1, the ramp sum, the Bézout bound and the avoidance step are proved (Lean). Excluding a component that lies in every candidate generator is **false in its unlocalized form** (Lean: O3 control 2). After localizing at the grid, my reading is that it needs degrees of components and lengths of primary components (argued, from recollection of the classical proof; no source read); Mathlib has neither (lookup, §5). I showed that one route fails, not that none works. Per the council gate I stopped after the Stage 1 theorems. Recommendation: release this slot unless a written proof of the goal in §6 below exists first (`CLAUDE.md` §6.11: no Lean for an idea that has not survived).

## 1. Target

`hirr` in `GaGm3RankOneStabilizerClosure.eq_zero_onScale_of_zero_stabilizer_irreducible`: for irreducible `Q` in the box `(N¹⁸, N⁷, N⁷, N⁷)` with `deg₀ Q ≥ 1`, `deg₁ Q + deg₂ Q ≥ 1`, `IsRelPrime Q (D_W Q)`, trivial lattice stabilizer:
`8 (N¹⁸+1)(N⁷+1) · gridJetSum(N¹⁸, N¹¹, Q) ≤ polyDegWeight(N¹⁸, N⁷, Q) · N⁴⁰`.
With `q = deg Q`, `q_T = q₁+q₂+q₃`, `m_p = min(ord_p Q, N¹⁸)`: `Σ_p m_p ≲ q₀N²²/8 + q_T N³³/8`.

## 2. Evidence class of each claim

| Evidence class | Content |
|---|---|
| **Lean-elaborated** (staging check; standard three axioms on all 50 declarations) | Everything in §3, both O3 controls, the corollary |
| **Script-checked** (exact rationals, `γ = 1`, degrees ≤ 3, three or four small cases) | §5 tables, and the three script facts quoted in O-2 |
| **Argued only** (derived in this session, not checked by machine or against a source) | The rest of O-2, all of O-3 and O-4, the parameter example for `hne`, the identification of `bezoutNumber` (defined as `2 * pairSum`) with the sum over 24 permutations, every statement about Philippon's argument (recollection; no source fetched) |

## 3. What is proved (Lean)

| Name | Statement |
|---|---|
| `boxHilb_sup_span_add_le`, `…_add_sub_le` (**Lemma 1**) | `P ≠ 0`, `deg P ≤ δ`, `P` non-zero-divisor mod `I` ⟹ `H(I+(P); D+δ) + H(I; D) ≤ H(I; D+δ)`; also `H(I+(P); D) + H(I; D−δ) ≤ H(I; D)` for `δ ≤ D` |
| `ramp_codim_three`, `ramp_codim_two`, `ramp_codim_two_sq` (**Lemma 2a**) | `n·m ≤ H(J₃; L+nδ)`; `m·n(n+1) ≤ 2H(J₂; L+nδ)`; `n²·m ≤ H(J₂; L+2nδ)` |
| `boxHilb_le_pairSum` | Koszul upper bound `H(J₂; D) ≤ Σ_{i<j}(qᵢrⱼ+qⱼrᵢ)(D_k+1)(D_l+1)` for relatively prime `Q, R ∈ J₂` |
| `ramp_bezout_bound_chain` (**Lemma 2b**) | `m ≤ bezoutNumber q r δ = Σ_σ q_{σ0} r_{σ1} δ_{σ2} δ_{σ3}`; `bezoutNumber_le_box`: `≤ 24·D₀·D₁³` on the box |
| `sum_jet_orders_le_bezout`, `…_of_regular` | Multiplicity Bézout inequality for `D_W`-jets at distinct points, for a chain `J₂ ≤ J₃ ≤ J₄` or a regular sequence |
| `exists_nzd_mem_of_not_le_associatedPrimes` (**Lemma 3a**) | A `ℂ`-subspace in no associated prime of `R/I` contains a non-zero-divisor mod `I` |
| `regular_chain_or_obstruction` (**Lemma 3b**) | For `Q, R ∈ J₂` and `V ≤ B(δ)`: an associated prime of `J₂` contains `V`, or one of `J₂+(P₃)` does, or the Bézout inequality holds |
| `gridJetSum_le_of_chain`, `gridJetSum_le_of_dW_regular_chain` | `gridJetSum T S Q ≤ S²·t + bezoutNumber …` from a chain vanishing to order `jetOrder − t` on the grid |
| `weighted_estimate_of_chain` | For one `Q`, `N ≥ 384`: chain data with `16t ≤ N¹¹ q_T` and `bezoutNumber ≤ 24 q₀ N²¹` ⟹ the inequality of `hirr` |
| `o3_hilbert_difference_needs_nzd` | `I = (X₀)`, `P = X₀`: Lemma 1 fails without the non-zero-divisor hypothesis |
| `o3_trivial_stabilizer_obstruction` | `Q = X₁X₀ + X₂` is irreducible, has `deg₀ ≥ 1`, `deg₁ + deg₂ ≥ 1`, is relatively prime to `D_W Q` and has trivial lattice stabilizer under `hne` (the upper degree bounds of `hirr` are not in the statement; all degrees are `≤ 1`); `(Q, D_W Q) = (X₁, X₂)` contains all translates and all `D_W`-iterates of `Q` |
| `weighted_estimate_obsPoly` (corollary) | The inequality of `hirr` for that `Q`, via the unit chain; exercises only the `S²·t` term |

Corrections to the council memos: the constant is **24, not 48** (summing the triangle `m·n(n+1)/2` exactly loses nothing against Bézout). The Koszul count is an upper bound for `H((Q,R); D)`, not its value (§5, cases A, B).

## 4. Obstruction log

- **O-1 (Lean).** Trivial lattice stabilizer of `(Q)` does not give a non-zero-divisor among translates and derivatives modulo `(Q, D_W Q)`: control 2. Its component `{X₁ = X₂ = 0}` contains no lattice point, so this refutes only the step that is not localized at the grid. The chain form of the Bézout bound allows localization (any `J₂ ⊇ (Q, D_W Q)` on which the jets vanish); for control 2 the localized ideal is `⊤` and the corollary closes that `Q`.
- **O-2 (derivatives only; part script, part argued).** For `Q = x₁x₃ − 1 + x₀ − x₀²/2`, script-checked: `(Q, D_W Q) = (x₀², x₀ + x₁x₃ − 1)`; `D_W²Q` is a zero divisor modulo it; a translate of `Q` is a non-zero-divisor. Argued: `Q` has contact order 3 along the surface `{x₀ = 0, x₁x₃ = 1}`, which passes through the lattice point `φ(0,0)`, and Padé-type `F(X₀, X₁X₃)` give such surfaces with contact order up to about `(q₀+1)(q₃+1)`. If so, the derivative route meets obstruction primes through grid points, and they are multiplicity phenomena.
- **O-3 (argued).** `gridJetSum` is a sum of **non-uniform** orders. A translate `τ_g Q` has order `m_{p+g}` at `p`, not `m_p`, so translates do not vanish with the profile of `Q`. Sketch of a repair, not checked: if the density `θ = M/(TS²)` exceeds the target, some level `k ≥ θT/2` holds on a set `A` of `≥ θS²/2` points; a count of triples gives shifts `g ≠ g'` with `|A ∩ (A−g) ∩ (A−g')| ≳ θ³S²/128`; a Bézout bound for `Q, D_W Q, τ_g Q, τ_{g'} Q` would then contradict `θ > w/8` once `N` exceeds about `2.5·10⁵` (the spare factor is exactly one `N`). Only two translates are affordable, so no generic combination is available.
- **O-4 (argued; the wall).** What remains is to show that not every admissible pair `(g, g')` (or derivative depth) is obstructed by a component through a grid point, or to count the grid points on such components. In the classical proof this is the induction over stabilizers of components, using the number and degrees of components of `V(Q, D_W Q, …)` and the lengths of their primary components (recollection of Philippon 1986; not read in this session). Mathlib has none of: degree of a subvariety, Hilbert–Samuel multiplicity or length of a primary component in this setting, Cohen–Macaulay rings, unmixedness.
- **Not evaluated.** Elimination over `ℂ(X₀)` (the fallback named in the council memo).

## 5. Checks run before the Lean (sympy 1.14, Gröbner bases over `ℚ`; scripts in the session scratchpad only; 11.6 s + 0.2 s)

`H(I; D)` = rank of the normal forms of the monomials of `B(D)`; `I₂ = (Q, D_W Q)`, `I₃ = I₂ + (P₃)`, `I₄ = I₃ + (P₄)`, `δ = (1,1,1,1)`, `m = H(I₄; L)`.

| Case | `deg Q`; `deg D_W Q` | `L`, `m` | Lemma 1 on the ramp | `n·m ≤ H(I₃; L+nδ)` | `n²·m ≤ H(I₂; L+2nδ)` | `H(I₂) ≤` Koszul | Bézout number |
|---|---|---|---|---|---|---|---|
| A `x₀x₁ + x₂x₃ + 2x₀ − x₁ + 3`, random `P₃, P₄ ∈ B(1,1,1,1)` | `(1,1,1,1)`; `(0,1,1,1)` | `(2,2,2,2)`, 10 | holds | holds | holds | 97 ≤ 157 | 18 ≥ 10 |
| B `x₀²x₁ + x₀x₃ + x₂x₃ − x₁x₂ + 1`, random `P₃, P₄` | `(2,1,1,1)`; `(1,1,1,1)` | `(2,1,1,1)`, 17 (an 81 s run at `L = (3,2,2,2)` gave 25) | holds | holds | holds | 139 ≤ 147 | 30 ≥ 25 |
| C control: `Q = x₁ − x₀³`, `P = D_W²Q` | — | — | **fails**, `12 > 8` | — | — | — | — |

Non-zero-divisor test (`(I₂ : P) = I₂`, colon by elimination):

| `Q` | `I₂` | translate by `(1; 2, 3, 5)` | `D_W² Q` |
|---|---|---|---|
| `x₀x₁ + x₂` | `(x₁, x₂)` | in `I₂` | in `I₂` (it is 0) |
| `x₁ − x₀³` | `(x₀², x₁)` | non-zero-divisor (`I₃ = ⊤`) | zero divisor |
| `x₁x₃ − 1 + x₀ − x₀²/2` | `(x₀², x₀ + x₁x₃ − 1)` | non-zero-divisor | zero divisor |
| generic `(1,1,1,1)` (case A) | — | non-zero-divisor | non-zero-divisor |

**Unmixedness was not tested**: sympy has no primary decomposition. The only related check is one polynomial through a rational point of `V(I₂)` in case A, which was a non-zero-divisor.

Mathlib lookup (pinned `v4.36.0`). Found: `Ideal.minimalPrimes`; `associatedPrimes`, `associatedPrimes.finite`, `biUnion_associatedPrimes_eq_zero_divisors`, `minimalPrimes_annihilator_subset_associatedPrimes`; Krull's theorems (`Ideal.height_le_spanFinrank`); `RingTheory.Sequence.IsRegular`; `IsLasker` (existence of primary decompositions); `Ideal.subset_union_prime`; `Subspace.biUnion_ne_univ_of_top_notMem`. Not found: Cohen–Macaulay, unmixedness, degrees or Hilbert functions of components, lengths of primary components.

## 6. Remaining goal for Wave 14 (sufficient; truth unknown)

For all `N ≥ 384` and every `Q` meeting the hypotheses of `hirr`, produce
`δ, P₃, P₄, J₂ ≤ J₃ ≤ J₄, t` with: `Q, D_W Q ∈ J₂`; `P₃ ∈ J₃ ∩ B(δ)` a non-zero-divisor mod `J₂`; `P₄ ∈ J₄ ∩ B(δ)` a non-zero-divisor mod `J₃`; `bezoutNumber (deg Q) (deg D_W Q) δ ≤ 24·deg₀Q·(N⁷)³`; `16t ≤ N¹¹ q_T`; and `J₄ ≤ jetIdeal γ p (jetOrder γ p N¹⁸ Q − t)` at every grid point `p`.
A scratch `example` (not in the deliverable) feeds exactly this hypothesis through `weighted_estimate_of_chain` into `eq_zero_onScale_of_zero_stabilizer_irreducible` and elaborates, so the shapes match the compiled statement. No falsification run was made on this goal or on `hirr`. It is not known to hold for every admissible `Q`; the unit chain covers only the case `m_p ≤ t` everywhere.

## 7. Deviations from the brief, and what was not run

- **Control 2** is not the dependent-triple control named in the brief. I proved no statement that uses independence of `(a, b, γ)`, so a control for it would test nothing here; `o3_jet_order_necessary` already sits in `Verified/`. Control 2 instead tests the hypothesis the route depends on.
- **`hne`** (`e^{a l τ} ≠ e^{b l τ}` for `l ≠ 0`) is an extra hypothesis of control 2; it does not follow from independence and `τ ∉ ℚ`. Example where all hold (argued): `a = 1`, `b = √2`, `γ = √3`, `τ = √2`.
- **Ran:** `fast_staging_check.py` (PASS, 42 theorems, about 2.2 s); raw-file Gate 4 grep with `/usr/bin/grep` (RC = 1, with a positive control); a fixed-string count of `#eval` anywhere in the file (0). The checker parsed 26 of 42 axiom lines (wrapped output); a separate run parsed all 50 declarations: `propext`, `Classical.choice`, `Quot.sound` only.
- **Not run:** `lake build`, Gate 5 replay, Gate 6, `lake comparator`, CI. The check used the prebuilt `Verified/` oleans of 2026-11-29; the six modules used have no later commits, but each olean is older than its commit (by 3 to about 80 minutes) and I did not confirm they match.
- **Copied from `Verified/`:** nothing. Imports: two Mathlib modules and `PiTower.Verified.GaGm3RankOneStabilizerClosure`.
