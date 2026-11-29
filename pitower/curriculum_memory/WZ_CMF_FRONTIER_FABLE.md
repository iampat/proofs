# WZ-CMF Frontier — Claude Fable 5.2 explorer (PiTower Round 4, Track III, `R4.2a` / `R4.2b`)

**Scope.** Wilf–Zeilberger rational certificates and higher-rank conservative matrix fields (CMFs)
for irrationality measures of ζ(2), ζ(3), Catalan's constant G and L(2, χ₋₃).
**Outcome class.** `ADVANCE`-type contribution: benchmark reproductions, certified floors of the
searched families, search-space pruning. **No record is claimed** (`breakthrough_claimed = false`).

| Artifact | Path |
|---|---|
| Engine (clean-room) | `pitower/prm_search/fable_wz_cmf_search.py` |
| Tests (26, ≈ 9 s) | `pitower/prm_search/test_fable_wz_cmf.py` |
| Certified report | `pitower/contracts/irrationality/r4_fable_wz_cmf.json` |
| Live snapshot | `pitower/prm_search/snapshots/fable_wz_cmf_snapshot.json` |

---

## 1. Result at a glance

| Constant | Best result of this explorer | Round 4 baseline (Part I, not re-verified here) | Status |
|---|---|---|---|
| ζ(2) | μ ≤ **5.441242507451411** on the oblique direction (12,12,14,14,13) | 4.62675 | re-derivation (prior: Rhin–Viola 1996); **above** baseline |
| ζ(2) | μ ≤ 5.981230791410056 on (5,7,7,8,8) — best direction with entries ≤ 8 | — | certified scan floor |
| ζ(2) | μ ≤ 11.850782191052343 on the classical 1D ray (1,1,1,1,1) | — | anchor (prior: Apéry / Beukers 1979) |
| ζ(3) | μ ≤ **5.716019840724028** on the oblique kernel L=(7,8,9,10), R=7, D=(20,21) | 5.4197 | re-derivation level (prior: Rhin–Viola 2001, 5.513891); **above** that record and the baseline |
| ζ(3) | μ ≤ 6.687834229819756 on L=(5,6,6,7), R=5, D=(14,15) — best kernel class with L ≤ 8, R ≤ 3 | — | certified scan floor |
| ζ(3) | μ ≤ 13.417820233353766 on the diagonal of the 3×3 field | — | anchor (prior: Apéry 1979) |
| L(2, χ₋₃) | **no certificate**: best efficiency c₀/c₂ = 0.599 (need > 1) | 13.6839 | 2-term WZ-CMF trajectories pruned |
| Catalan G | **no certificate**: best efficiency c₀/c₂ = 0.300 (need > 1) | 270 | 2-term WZ-CMF trajectories pruned |

Notation: a trajectory gives exact forms ℓₙ = qₙ·ξ − pₙ with |ℓₙ| = e^(−c₀ n), |qₙ| ≤ e^(c₁ n),
and integer normaliser Dₙ = e^(c₂ n). Then τ = c₀ − c₂, σ = c₁ + c₂ and **μ̂ = 1 + σ/τ** when τ > 0.
"Efficiency" is c₀/c₂; a proof of irrationality needs it to exceed 1.

**1D classical rays versus oblique directions:** ζ(2) 11.8508 → 5.4412; ζ(3) 13.4178 → 5.7160.
In both cases the gain needs a *transformation orbit* of kernels, not just a better direction.

---

## 2. O5 claims ledger

| ID | Deliverable | Novelty tag | Evidence class | External / human gate | Literature check |
|---|---|---|---|---|---|
| F1 | WZ-certificate / CMF engine with exact flatness (5-axis ζ(2) field; 3×3 ζ(3) and L(2,χ₋₃) fields; 2×2 Catalan field) | `routine` | `certified computation` | no | 2026-11-28 † |
| F2 | μ(ζ(2)) ≤ 11.8507821910523 on the classical ray, from kernels alone | `numerical` | `certified computation` | no | 2026-11-28 † |
| F3 | μ(ζ(2)) ≤ 5.44124250745141 on (12,12,14,14,13) via the orbit prime-window law over the full order-120 group — parameter-only benchmark reproduction by a second, independent method | `numerical` | `certified computation` | no | 2026-11-28 † |
| F4 | ζ(2) scans with the full group: best direction with entries ≤ 8 is (5,7,7,8,8), μ ≤ 5.98123079; no ±1 neighbour of the Rhin–Viola direction improves on it | `numerical` | `certified computation` | no | 2026-11-28 † |
| F5 | μ(ζ(3)) ≤ 13.4178202333538 on the diagonal of the 3×3 derivative field | `numerical` | `certified computation` | no | 2026-11-28 † |
| F6 | Catalan: no convergent 2-term trajectory among 222 reflection-symmetric kernels scored with the exact law (72 double-pole, 150 triple-pole; max efficiency 0.300); clean-room re-derivation of the recurrence λ² − 11λ − 1 | `numerical` | `certified computation` | no | 2026-11-28 † |
| F7 | L(2,χ₋₃): no convergent 2-term trajectory among 412 cubic kernels (392 pass the gate, all scored with the exact law; max efficiency 0.599) + dual well-poised kernels; cubic and dual forms proportional for n ≤ 40 | `numerical` | `certified computation` | no | 2026-11-28 † |
| F8 | Structural explanation of F6/F7 (scale obstruction); all-n validity of proportionality and cone degeneracy | `routine` | `LLM-audited (unrefereed)` | no | 2026-11-28 † |
| F9 | ζ(3) oblique directions: certified μ(ζ(3)) ≤ 5.716020 with the Bailey/S5 orbit law and decay from the positive ₇F₆ series. **Depends on** two steps not machine-checked for all n: Bailey's formula and its factorial cocycles (written from memory, verified exactly for n ≤ 6 / n ≤ 3 on orbit edges) and the unrefereed valuation lemma | `numerical` | `certified computation` | no | 2026-11-28 † |
| F10 | Transformation groups recovered by the engine: ζ(2) group completed to order 120 by exact search (4th generator χ); ζ(3) kernel transformations with factorial cocycles derived from Bailey's formula and verified exactly | `numerical` | `certified computation` | no | 2026-11-28 † |

† Offline check: model knowledge through mid-2026 plus the dated sources of `purposes_round4.md`
Part I. **No live literature search was run by this explorer**, and the post-cutoff baselines
(4.62675, 5.4197, 270, 13.6839) were taken as given, not reconstructed. Prior art named from
memory: Apéry 1979, Beukers 1979, Bailey 1935, Rhin–Viola 1996 / 2001, Hata 2000, Zudilin
2003 / 2004 / 2014, Rivoal–Zudilin 2003.

---

## 3. What "certified" means here

Every reported bound separates three claims; μ is called certified only when all three hold.

| Claim | How it is established | ζ(2) rays | ζ(3) rays | G / L(2,χ₋₃) |
|---|---|---|---|---|
| Exponents enclosed | `mpmath.iv` at 110 dps; saddle roots by Krawczyk; window integral with interval digamma | yes | yes | c₂ yes; c₀, c₁ numeric |
| Remainder follows the small root | positive-term series ⇒ Laplace asymptotics are two-sided | yes | yes, through the positive ₇F₆ series (Ball's series on the diagonal); identities re-verified exactly for n ≤ 6 (n ≤ 40 on the diagonal), all-n validity is classical (Bailey) | not needed (τ < 0) |
| Denominator law for all n | valuation lemma (§4.5) on exact cells of the limiting window function + PNT | yes | yes | yes (upper bound on Dₙ) |

- Exact `gmpy2.mpq` forms (qₙ, pₙ) are tabulated for n = 1…40 with SHA-256 digests (n ≤ 20 / 10 for
  the two heaviest twisted kernels), each with a rigorous non-zero remainder enclosure.
- Remainder precision is set per n from the size of qₙ (up to 1480 dps at n = 40 on the best
  ζ(3) kernel, 1114 dps on the Rhin–Viola direction); 100 dps is only the floor.
- The denominator lemma is elementary but **not machine-checked**; it was audited against exact
  valuations: 0 violations in > 4000 (kernel, n, prime) checks over 8 kernel families, including
  the ramified primes 2 and 3, and it is attained in 79–100 % of the cases.
- Interval endpoints agree to ≥ 30 digits; the μ enclosures are ≈ 10⁻⁷⁵ wide.

---

## 4. Engine (clean-room, derived from the mathematics)

1. **Brick kernels.** R(t) = ∏(t + a)ₘ/m! · ∏ m!/(t + b)ₘ₊₁ with exact rational offsets
   (integers, halves, thirds). Exact partial fractions give the kernel sum as
   `rational + Σ coeff · {ζ(j, a₀), η(j, a₀), ψ(a₀)}`, mapped to named periods by a 31-row table
   (each row re-verified numerically at 45 digits).
2. **WZ certificates.** For contiguous kernels R₀…R_K the engine solves
   Σ cⱼ Rⱼ(t) = σ·S(t+1) − S(t) with S = w·B(t−1)·U by exact linear algebra (Zeilberger with
   generic parameters) and re-proves the identity on more points than its degree.
3. **Conservative matrix fields.** Contiguity matrices Mᵢ(x) act on the state
   (1, ℓ(x), ℓ(x+e_b), …); the leading 1 carries the WZ boundary terms so the rational parts live
   in the state. Flatness Mⱼ(x+eᵢ)Mᵢ(x) = Mᵢ(x+eⱼ)Mⱼ(x) is checked exactly.
4. **Asymptotics, two methods.** Laplace saddle of the size function (rigorous for positive
   sums) and characteristic roots of the WZ recurrence along the ray.
5. **Prime-window denominator law.** For p ∤ N and p² > extent,
   v_p(qₙ), v_p(pₙ) ≥ min over poles κ of `E_p(κ) − max((o−1)·w + (1+deriv)·u, (o+deriv)·u)`;
   the limiting window function is evaluated exactly on its breakpoint arrangement and
   integrated against dx/x² (digamma tail).
6. **Transformation orbits.** Several kernels with the same sum (up to explicit factorial
   ratios) may be used prime by prime; the law is the maximum over the orbit. Every identity is
   verified exactly on the linear forms before it may enter a law.

| Field | Axes | Rank | Flatness checks |
|---|---|---|---|
| ζ(2) Beukers | (h,i,j,k,l) | 2 | 40/40 (all 10 axis pairs at 4 points) |
| ζ(2) 2-axis | (n,m) | 2 | 15/15 |
| ζ(3) derivative | (n,m) | 3 | 10/10 — no rank-2 field exists |
| L(2,χ₋₃) cubic | (M,n) | 3 | 7/7 — no rank-2 field exists |
| Catalan symmetric | (M,K), N = 2K | 2 | 6/6 |

Exact cocycle walks along the diagonals and along oblique directions (e.g. (5,7,6,7,7) in the
5-axis field) reproduce the directly computed partial-fraction forms.

---

## 5. ζ(2): classical 1D ray versus oblique directions

- **Anchor.** Ray (1,1,1,1,1): WZ recurrence −36ℓ₅ + 465ℓ₆ + 49ℓ₇ = 0, roots ∓φ^(∓5),
  c₀ = c₁ = 5 log φ, c₂ = 2 ⇒ μ ≤ 11.850782191052342695952876051.
- **Group.** τ, σ and φ (Thomae's ₃F₂(1) transformation) generate only an index-2 subgroup
  (60 elements). The scan exposed this: two neighbours of the record direction had exactly its μ
  without being in the orbit. An exact search at the generic point (6,9,13,11,8) found 120
  invariant parameter vectors and extracted the simplest missing element
  χ: (h,i,j,k,l) → (h, i, k+l−i, i+j−l, l). The full group has order 120
  (320 orbit identities verified exactly, 0 failures).
- **Benchmark (O4).** Orbit law over 60 kernels on 1428 exact cells: c₂ = 19.9342915971283, with
  c₀ = 31.2717885712077, c₁ = 30.4182818922548 ⇒
  **μ ≤ 5.44124250745141106333207190041**, equal to the classical value to all printed digits
  (same c₂ with the 30 kernels of the subgroup). A single kernel alone gives c₂ = 23.7677 and
  only μ ≤ 8.2209 — the orbit is essential.
- **Scan, entries ≤ 8, full group** (554 canonical directions, exact law): 136 converge; best
  (5,7,7,8,8) with μ ≤ 5.9812307914 (single kernel: 9.889), then (6,8,7,8,8) 7.0010 and
  (5,7,7,7,8) 7.1037.
- **Neighbourhood of the record direction** (39 canonical directions within ±1 in one or two
  coordinates, full group): the record class is strictly best; next 6.0810 at (12,12,15,15,13).
- **The cone is complete.** Outside the classical cone the ζ(2)-coefficient vanishes identically
  (562 of 562 lattice points with entries ≤ 4): directions leaving it are gated at −∞.
- **Whipple.** The very-well-poised ₆F₅(−1) representation (triple poles, alternating) is
  derived and verified exactly, but adds no p-adic information inside the cone
  (0 improvements in 1912 checks; orbit law unchanged).
- **Not reproduced:** 5.0954 (Zudilin 2014) needs representations beyond this orbit.

---

## 6. ζ(3): classical diagonal versus oblique directions

- **Field.** The 2-axis derivative kernel [(t−n)ₙ/n!]²[m!/(t)ₘ₊₁]² is **not** rank 2: the engine
  proves no 3-term contiguity and finds a 3×3 field whose forms are 2-term (1, ζ(3)) exactly on
  n ≤ m and pick up ζ(2) for n > m.
- **Diagonal.** Roots (1+√2)^(±4) and 1; c₂ = 3 exactly (dₙ³) ⇒
  μ ≤ 13.4178202333537657845801992466.
- **Small oblique rays lose.** All 146 distinct kernels with entries ≤ 3 are worse than the
  diagonal under a single-kernel law (best 16.34).
- **Hidden transformations, first seen by exact search.** Among kernels with entries ≤ 4, 383
  pairs of distinct rational kernels share p/q at n = 1 and 92 stay proportional at n = 2; e.g.
  (1,2;1,1;1,2) ~ (1,3;0,2;0,2) with multiplier (−1)ⁿ C(2n,n)/C(3n,n), exact for n ≤ 6.
- **… then derived.** A balanced derivative kernel is a Barnes integral J(L;R;D); Bailey's
  formula makes it a very-well-poised ₇F₆(1), symmetric in five parameters. Each kernel gets up
  to 19 companions (classes of up to 20 kernels) with factorial multipliers N(K,j)/N(K′,j′),
  N = ∏Γ(Lᵢ)·∏_{i≠j}Γ(R+Lᵢ). The ₇F₆ itself is a positive series, which makes the decay rigorous.
- **Scan** (6341 kernel classes, L ≤ 8, R ≤ 3; 1965 with a verified positive series; orbit law):
  315 converge; floor 6.6878342298.
- **Local search** (archival, stopped deliberately after 141 classes): ±1 perturbations of
  scaled best directions. The bound keeps improving with the scale; the best class found was
  then certified in full and the scaling was stopped there.

| Kernel (L; R; D) | Orbit | c₀ | c₁ | c₂ orbit (single) | μ ≤ orbit (single) |
|---|---|---|---|---|---|
| (7,8,9,10); 7; (20,21) | 20 kernels, 1212 cells | 39.9294092858 | 41.0511382728 | 25.7621128426 (29.5412) | **5.7160198407240281** (7.7954) |
| (5,6,6,7); 5; (14,15) | 14 kernels, 576 cells | 28.3957633406 | 28.9790359519 | 19.8167828633 (22.0894) | 6.6878342298197563 (9.0979) |
| (6,6,7,7); 2; (14,14) | 5 kernels, 396 cells | 26.0310142620 | 26.2816694071 | 18.9406113119 (20.1243) | 7.377956378108955 (8.8565) |
| (1,1,1,1); 0; (2,2) — diagonal | 1 kernel | 3.5254943481 | 3.5254943481 | 3 | 13.4178202333538 |

- Dual method: the numerically extrapolated recurrence roots agree with the rigorous exponents
  (e.g. −39.92940929 / +41.05113827 for the best kernel, −28.39576335 / +28.97903595 for the
  L ≤ 8 floor).
- The value 7.377956… of the symmetric kernel coincides with the bound published by Hata (2000)
  to the digits recalled — an unplanned benchmark agreement, not independently sourced here.
- **Not reproduced:** 5.513891 (Rhin–Viola 2001). No complete scan was run beyond L ≤ 8, and the
  orbit (Bailey/S5 companions of the equal-zero-start bracketing) may still miss part of the
  order-1920 group. Anything below 5.513891 from this engine must be treated as a bug until
  falsified.

---

## 7. L(2, χ₋₃): pruned

| Kernel | c₀ | c₁ | c₂ (exact law) | Efficiency | Recurrence |
|---|---|---|---|---|---|
| cubic, symmetric ray (zeros at thirds, integer double poles) | 3.52549 | 3.52549 | 6.74102 (3-adic 3.29584 + windows 3.44518) | 0.523 | order 3, roots (1+√2)^(±4), 1 |
| cubic, staggered pole bricks (best of 412; 392 pass the gate, exact law) | 5.89510 | 5.37186 | 9.83676 | **0.599** | order 3 |
| dual well-poised (poles at thirds, positive terms) | 3.52549 (Laplace, rigorous) | 3.52549 | 6.74102 (no 3-adic part) | 0.523 | order 2 |

- Forms are clean 2-term, e.g. 22·L − 103/6 and (890/3)·L − 83443/360.
- Cubic and dual kernels give **proportional forms** for all n ≤ 40 (ratios 27/8, 243/70, …):
  two representations of one rank-2 object, with identical provable denominator exponent.
- The exact integer-normalised remainders grow: log|Dₙℓₙ|/n = +1.98, +2.41, +2.74 at
  n = 11, 21, 40.

## 8. Catalan G: pruned

| Kernel | c₀ | c₁ | c₂ (exact law) | Efficiency |
|---|---|---|---|---|
| best of the scan: triple poles, C=4, b=(0,0,1), zero pair (−2,2), factor 2t+Cn | 6.66548 | 7.00528 | 22.21098 | **0.300** |
| triple-pole well-poised, N = 2n (roots ∓φ^(∓5) per N, i.e. λ² − 11λ − 1) | 4.81212 | 4.81212 | 18.43554 (2-adic 5.54518) | 0.261 |
| best double-pole symmetric | 3.12252 | 8.14444 | 13.68443 | 0.228 |

- Scan: 222 reflection-symmetric kernels (72 double-pole; 150 triple-pole **with** the
  antisymmetric factor 2t + Cn that the reflection parity requires), all scored with the exact
  window law: 0 converge. For 56 of them no recurrence of order ≤ 4 exists and the exponents are
  slopes fitted on exact forms (their efficiencies are ≤ 0.17).
- Parity matters: an earlier pass enumerated the triple-pole kernels *without* that factor and
  all 192 carried π or β(3) — gated at −∞. Likewise the double-pole kernel on odd n gives pure
  π-forms such as (5/2)π − 8.
- The C=2 triple-pole kernel re-derives the Apéry-like Catalan recurrence (prior: Zudilin 2003).

## 9. Rank-1 WZ fields are accelerations, not certificates

Pure-pole kernels [n!/(t+a)ₙ₊₁]² satisfy first-order WZ relations with boundary terms for all
four constants (qₙ = C(2n,n)-type, e.g. 54·L − 15561/400). The approximants converge like 4⁻ⁿ,
but the remainder qₙξ − pₙ itself does not decay exponentially (c₀ = 0), so there is no
irrationality information.

---

## 10. Why G and L(2, χ₋₃) fail: the scale obstruction

- Decay exponents scale with the number n of poles.
- Harmonic denominators scale with 2n for G (odd integers up to 2n) and 3n for L(2, χ₋₃)
  (integers prime to 3 up to 3n), squared for double poles.
- The classical margin c₀/c₂ = 1.20 (Apéry) … 1.57 (Rhin–Viola) is therefore divided by roughly
  2 resp. 3, and the 2-adic / 3-adic brick losses take a further share.
- Direction search and prime-window eliminations move the efficiency by tens of per cent, not
  by the factor 1.7 (L) or 4 (G) that is missing.

This statement is an explanation (`LLM-audited`), not a theorem; the certified part is the
table of exponents above. The orbit technique that worked for ζ(2) and ζ(3) was **not** tried
on the G / L kernels; it would have to recover those same factors.

---

## 11. Three ways we fooled ourselves (and one more)

1. **A fake record.** A 40-sample midpoint proxy of the orbit window integral gave c₂ = 14.6 and
   μ(ζ(2)) = 3.7, below every published value. It was treated as a bug: the integrand carries
   the weight dx/x², so coarse cells near small x are meaningless. The exact cell arrangement
   gives 19.9342916 and the classical 5.4412425. The first G / L(2, χ₋₃) scan tables had been
   ranked with that proxy too; they were re-scored, and every scan table now uses the exact law.
2. **Representation-dependent denominators.** Starting the Beukers sum at t = 0 instead of at
   the left end of its zero block inflated c₂ from 2 to 3 on the Apéry ray (and from 3 to 4 for
   the ζ(3) Barnes bracketing); Ball's well-poised ζ(3) series proves only 5.77 where the truth
   is 3. Bounds are reported only for the best *proved* representation.
3. **Finite-n flattery.** True reduced denominators at n = 40 give exponents 1.49 (ζ(2), truth
   2) and 2.61 (ζ(3), truth 3). A "δ > 0" read off from n ≤ 40 for G or L(2, χ₋₃) would be an
   artefact; only asymptotic laws enter μ̂.
4. **Pattern-matching a group law.** Two exact examples suggested a "gap absorption" rule for
   ζ(3) kernels; an exact test falsified it on 20 of 20 further instances. The rule was dropped
   and the transformations were derived from Bailey's formula instead.

Related guard: a too-small or ramified sampling prime now raises `WindowPrimeError` instead of
being readable as "nothing divisible".

---

## 12. Search-space pruning and next frontier

**Closed by this explorer**

- Catalan: reflection-symmetric kernels with one half-integer zero pair (± an integer pair):
  72 double-pole and 150 triple-pole, exact law, max efficiency 0.300.
- L(2, χ₋₃): cubic thirds-kernels (2 thirds bricks ± integer partner brick, 2 pole bricks) and
  their dual well-poised form.
- ζ(2): directions outside the classical cone; the Whipple representation inside it; all
  directions with entries ≤ 8 (floor 5.9812) and the ±1 neighbourhood of the record direction.
- ζ(3): small oblique rays (entries ≤ 3); balanced Barnes kernels with L ≤ 8, R ≤ 3 under the
  Bailey/S5 orbit (floor 6.6878; larger kernels do better, best certified 5.7160).
- All four: rank-1 WZ fields (accelerations).

**High-reward next**

- ζ(3): run a complete scan beyond L ≤ 8 and add the remaining transformations of the
  order-1920 group to the orbit; target: reproduce 5.513891 exactly (as was done for ζ(2)),
  and only then look past it.
- ζ(2): representations beyond ₃F₂(1)/₆F₅(−1) (the ₇F₆(1) family and its larger group); target:
  reproduce 5.0954. Any new representation can be fed straight into `orbit_law`.
- G / L(2, χ₋₃): more direction search is unlikely to help; a mechanism that does not pay
  lcm(1..2n)² or lcm(1..3n)² is needed (e.g. arithmetic holonomy bounds applied to the
  generating functions of the trajectories found here).
- Symbolic-in-parameters WZ certificates (rational reconstruction) to turn the extrapolated
  characteristic polynomials of the twisted kernels into proofs.

---

## 13. Reproduce

```bash
# from the repository root
pitower/.venv/bin/pytest pitower/prm_search/test_fable_wz_cmf.py -q      # 26 tests, ~9 s
```

Every scan can be re-run from the module (`scan_specs_catalan`, `scan_specs_L3`,
`zeta2_scan_directions`, `zeta3_scan_classes` with `exact_scan_score`, `beukers_direction_score`,
`zeta3_class_score`); only the stopped ζ(3) local search is archival.

The tests re-verify the stored report (digests, the ζ(2) and ζ(3) orbit cells and their interval
integrals, scan verdicts) and include true negatives: a perturbed certificate fails, a perturbed
matrix breaks flatness, a wrong constant fails the linear-form check, planted or parity-induced
third periods trip the gate, a corrupted factorial cocycle is rejected, an n = 1 coincidence
that is not a transformation is detected, and degenerate / mis-declared forms are rejected.
