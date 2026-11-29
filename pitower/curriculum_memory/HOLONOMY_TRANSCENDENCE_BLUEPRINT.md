# HOLONOMY TRANSCENDENCE BLUEPRINT — arithmetic holonomy and $\pi$ (Round 4, Track I)

**Author:** `@opus-holonomy-audit` · **Date:** 2026-11-28 · **Calculator:** [`prm_search/holonomy_blueprint.py`](../prm_search/holonomy_blueprint.py) · **Tests:** [`prm_search/test_holonomy_blueprint.py`](../prm_search/test_holonomy_blueprint.py) (30/30 pass, about 1 s)

**Primary source (read from the arXiv HTML, clean-room):** F. Calegari, V. Dimitrov, Y. Tang, *Arithmetic holonomy bounds and effective Diophantine approximation*, `arXiv:2510.04156` (5 Oct 2025): Thm 2.1 (= Thm 2.5.1 of `arXiv:2408.15403`), Prop 2.4, Thm 2.6, Lemma 3.2, §3.3, Eq. (3.13), Thm 5.1.

## 0. Claims ledger for this deliverable

| # | Claim | Evidence class | Novelty tag |
|---|---|---|---|
| H1 | Closed forms of the Lemma 3.2 maps at $(\alpha,\beta)=(-\tfrac12,\tfrac12)$: $\psi(z)=\tfrac12\sin 2z$, $\varphi(z)=-\tfrac12\cos\sqrt{\pi^2/4+2\pi z}$ (with $u=i\pi/4$) | `certified computation` (agree with Lemma 3.2 to $10^{-12}$) plus a hand derivation (§1.3) | `exposition` (not printed in the source) |
| H2 | Pullbacks: $\varphi^*H=-2v/\sin v$ with $v^2=\pi^2/4+2\pi z$, and $\psi^*H=-(4z+\pi)/\cos 2z$ | hand proof + tests; the real-variable core (S5) **is proved in Lean** (scratch, 0 warnings) | `exposition` |
| H3 | The denominators of $B^j$ divide $\prod_{i\le j}[1..\lfloor n/i\rfloor]$ | `certified computation` (exact `Fraction`, $n<60$, $j\le 6$); stated in the source without proof | — |
| H4 | Exact Thm 2.1 cap for $\{1,H,\dots,H^k\}$: $\tau = H_k - \frac{k}{2(k+1)}$ (the paper uses the weaker bound $\sum 1/j$) | exact rational, checked against the definition | `exposition` |
| H5 | Holonomy energies: $I(\varphi(R^2\cdot))\approx 2.03R$, $I(\psi(R\cdot))\approx 1.62R$ | `numerical` (Jensen with exact preimage sets, cross-checked by brute-force 2D integration to $2\cdot10^{-3}$) | `numerical` |
| H6 | Smallest $(k,R)$ in the §3.3 contradiction, per degree $d$ (table in §1.6) | `numerical`, **conditional on the imported Thm 2.1/2.6** | `numerical` |
| H7 | Obstruction: the holonomy method cannot reach ${}^4\pi$ or $\pi^\pi$ (§3) | proof (O-a) + conditional on the period conjecture (O-b) | `exposition` |
| H8 | Status of the late-2026 $\mu(\pi)=2$ and Catalan claims (§4) | source inspection (arXiv abstracts, `openai/math` repo files) | — |

> [!IMPORTANT]
> The analytic holonomy bound (CDT Thm 2.1 / Thm 2.6) is **imported**. This deliverable proves no new theorem. Everything in it is either elementary and checked by machine, or labelled as conditional on that import.

---

## 1. Self-contained holonomy proof that $\pi$ is transcendental (following CDT §3.3)

### 1.1 The Apéry-limit form
Start from the $\nu\to0$ limit of the associated-Legendre ODE (3.3) and specialize at $x=2$ (so $a=1-x=-1$ and $\log a=i\pi$). Then replace $y$ by $iz$:
$$A(z)=(1-4z^2)^{-1/2}=\sum_m\binom{2m}{m}z^{2m}\in\mathbb Z[[z]],\qquad B(z)=-2A(z)\arcsin(2z),\qquad H:=B-\pi A=-\frac{2\arcsin(2z)+\pi}{\sqrt{1-4z^2}}.$$
Here $\arcsin(2z)=\sum_m \frac{2\binom{2m}{m}}{2m+1}z^{2m+1}$. This gives $B\in\sum_n \mathbb Z z^n/[1..n]$, and more generally the type of $B^j$ is $[1..n][1..n/2]\cdots[1..n/j]$ (H3).

### 1.2 Overconvergence and monodromy
- **Regular at $z=-\tfrac12$.** Write $w=2z\to-1$. Then $\arcsin w+\tfrac\pi2=\arccos(-w)$, and $\arccos(s)/\sqrt{1-s^2}$ is analytic at $s=1$. So $H$ extends analytically across $-\tfrac12$, where it takes the value $-2$. The singularity at $+\tfrac12$ remains, so $H$ still has radius of convergence $\tfrac12$. The overconvergence is "sideways": it shows up only after uniformizing.
- **Infinite dihedral monodromy.** A loop around $\tfrac12$ acts as $(A,B)\mapsto(-A,\,B+2\pi A)$. A loop around $-\tfrac12$ acts as $(A,B)\mapsto(-A,\,B-2\pi A)$. Their product is $(A,B)\mapsto(A,B+4\pi A)$, so $H\mapsto H+4\pi A$ has infinite order (checked in the tests through the deck translation $z\mapsto z+\pi$ of $\psi$: $\psi^*H(z+\pi)=\psi^*H(z)-4\pi\,\psi^*A(z)$). Hence **$H$ is transcendental over $\mathbb C(z)$**: an algebraic function has a finite continuation orbit. It follows that $1,H,\dots,H^k$ are linearly independent over $K(z)$ for every $k$.

### 1.3 Uniformization (H1, H2)
Lemma 3.2 gives the maps for a $(2,2,\bullet)$ local system on $\mathbb P^1\setminus\{\alpha,\beta,\infty\}$. At $(\alpha,\beta)=(-\frac12,\frac12)$ we have $\sqrt{\alpha\beta}=i/2$ and $u=\tfrac12\log i=i\pi/4$ (so $\tanh^2u=-1=\alpha/\beta$ and $\sinh^2u=-\tfrac12$). The maps reduce to:
$$\psi(z)=\tfrac12\sin(2z)\ \ (\text{order }1),\qquad \varphi(z)=-\tfrac12\cos\!\big(\sqrt{\pi^2/4+2\pi z}\big)\ \ (\text{order }1/2).$$
Both are $z+O(z^2)$. The function $\varphi$ is entire because $\cos\sqrt{w}$ is entire. Its critical points are $v=n\pi$ with $n\ne0$, and its critical values are $\pm\tfrac12$ (tests check this).
- $\varphi^*H$: put $2\varphi=-\cos v=\sin(v-\pi/2)$. Near $z=0$ this gives $\arcsin(2\varphi)=v-\pi/2$ and $\sqrt{1-4\varphi^2}=\sin v$, so $\varphi^*H=-2v/\sin v$. This is **even in $v$**, hence a single-valued meromorphic function of $v^2=\pi^2/4+2\pi z$ on all of $\mathbb C$, with poles at $v=n\pi$, $n\neq 0$.
- $\psi^*H=-(4z+\pi)/\cos 2z$ and $\psi^*A=1/\cos 2z$, both meromorphic on $\mathbb C$. This works for **every** value $\sigma(\pi)$ in place of $\pi$, which is what the non-overconvergent embeddings need.

### 1.4 The holonomy bound (imported)
**CDT Thm 2.1.** Let $f_1,\dots,f_m$ be holonomic, $\mathbb Q(x)$-independent, of denominator type $\mathbf b$, with $f_i(\varphi(z))$ meromorphic on $\mathbb D$, and suppose $\log|\varphi'(0)|>\tau(\mathbf b)$. Then
$$m\le\frac{\iint_{\mathbb T^2}\log|\varphi(z)-\varphi(w)|\,d\mu\,d\mu}{\log|\varphi'(0)|-\tau(\mathbf b)},\qquad \tau(\mathbf b)=\frac1{m^2}\sum_i(2i-1)\sigma_i .$$
Thm 2.6 is the adelic version over a number field $K$: one map $\varphi_v$ per place, averaged with the normalized local degrees.

*Sanity check that ties this to `T_R4_3b`:* take $\varphi(z)=Rz$ and $\mathbf b=0$. The energy is $\iint\log|Rz-Rw|=\log R$, so $m\le1$. The surviving space is $\mathbb Q(x)\cdot1$, i.e. integer-coefficient series that converge on $|z|\le R$ are polynomials. That is exactly `T_R4_3b`, already proved (`PiTower.HolonomyDimensionBound.r4_3b`).

### 1.5 The contradiction
Suppose $[\mathbb Q(\pi):\mathbb Q]=d<\infty$, and put $K=\mathbb Q(\pi)$. Apply Thm 2.6 to $\{1,H,\dots,H^k\}\subset K[[z]]$, using:
- $\varphi(R^2z)$ at the overconvergent embedding, where $|\varphi'(0)|=R^2$;
- $\psi(Rz)$ at the other $d-1$ embeddings, where $|\psi'(0)|=R$;
- $\varphi_v=z$ at the finite places. The finite set $S'$ absorbs the denominators of $\pi^i$.

The quotient is
$$k+1\ \le\ Q(d,k,R):=\frac{\tfrac1d\big[I(\varphi_{R^2})+(d-1)I(\psi_R)\big]}{\tfrac{d+1}{d}\log R-\tau_k}.$$
Since $I=\Theta(R)$ and $\tau_k=\log k+O(1)$, the choice $R=(4k)^{d/(d+1)}$ makes the denominator $\ge\log4-\gamma+o(1)>0$. The numerator is then $o(k)$, a contradiction for $k\gg_d1$. **So $\pi\notin\overline{\mathbb Q}$.** Tracking the measure through Prop 2.4 gives the printed $\mu(\pi)\le15.086$. That constant is *quoted, not reproduced* here: $\gamma$, $\rho$ and the Remark 2.7 constants are not printed.

### 1.6 Explicit thresholds (H5, H6; `contradiction_certificate`)
Here $I$ is computed by Jensen's formula with the exact preimage sets
$\psi_R^{-1}(\psi_R(z))=\{z+\pi n/R\}\cup\{\pi/(2R)-z+\pi n/R\}$ and $\varphi_{R^2}^{-1}(\varphi_{R^2}(z))=\{((v+2\pi n)^2-\pi^2/4)/(2\pi R^2)\}$.

| $d$ | exact $\tau_k$: first $k$, $R$, $Q$ vs $k+1$ | paper $\tau=\sum1/j$: first $k$, $R$ |
|---|---|---|
| 1 | $k=6$, $R\approx6.76$, $Q=6.804<7$ | $k=11$, $R\approx11.6$ |
| 2 | $k=39$, $R\approx33.9$, $Q=39.84<40$ | $k=111$, $R\approx89$ |
| 3 | $k=203$, $R\approx153$, $Q=203.97<204$ | $k=927$, $R\approx688$ |
| 4 | $k=1008$, $R\approx766$, $Q=1008.8<1009$ | none for $k\le4000$ on the grid $R\le2500$ |

**Reading the table.** Within each degree $d$ the argument is concrete. It is not uniform in $d$: $k^*(d)$ grows roughly like $e^{cd}$. Transcendence holds because every fixed $d$ eventually fails, not because one finite computation covers all $d$.

---

## 2. Lean subgoal signatures (they build on `T_R4_3b`)

All six signatures **elaborate** under Lean v4.36.0 with Mathlib `fc4f59e` (`lake env lean` on scratch `HolonomySubgoals.lean`; the only warnings are the `sorry` placeholders). **S5 is fully proved** (scratch `S5Proof.lean`, zero warnings).

```lean
-- S1 (DONE upstream: PiTower.HolonomyDimensionBound.r4_3b)
theorem S1_cauchy_integer_vanishing : PiTower.FrozenRound4.T_R4_3b

-- S2 Kronecker–Hankel (largely covered by BorelDworkRationality.poly_mul_eq_poly_iff_hankel_kernel)
def hankel (a : ℕ → ℚ) (n k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℚ := fun i j => a (n + i + j)
theorem S2_kronecker (a : ℕ → ℚ) (k n₀ : ℕ) (h : ∀ n, n₀ ≤ n → (hankel a n k).det = 0) :
    ∃ c : Fin (k+1) → ℚ, c ≠ 0 ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∑ i, c i * a (n + i) = 0

-- S3 Borel–Dwork, sequence form (Hadamard column trick + S1-style integrality + S2)
theorem S3_borel_dwork (a : ℕ → ℤ) (k : ℕ) (q : Fin (k+1) → ℂ) (hq : q 0 = 1) (R M : ℝ) (hR : 1 < R)
    (hg : ∀ n : ℕ, ‖∑ i : Fin (k+1), q i * (a (n + (k - (i:ℕ))) : ℂ)‖ ≤ M * R ^ (-(n:ℝ))) :
    ∃ L : ℕ, ∃ c : Fin (L+1) → ℤ, c ≠ 0 ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∑ i, c i * a (n + i) = 0

-- S4 untwisted arithmetic holonomy bound (CDT Thm 2.1, b = 0) = the real content of R4.3b
noncomputable def logEnergy (φ : ℂ → ℂ) : ℝ := (1 / (4 * Real.pi ^ 2)) *
  ∫ s in (0:ℝ)..(2*Real.pi), ∫ t in (0:ℝ)..(2*Real.pi), Real.log ‖φ (exp (s*I)) - φ (exp (t*I))‖
theorem S4_holonomy_bound (m : ℕ) (a : Fin m → ℕ → ℤ) (φ : ℂ → ℂ) (r : ℝ) (hr : 1 < r)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 r)) (hφ0 : φ 0 = 0) (hφ' : 1 < ‖deriv φ 0‖)
    (hholo : ∀ i, ∃ (L : ℕ) (p : Fin (L+1) → Polynomial ℚ), p (Fin.last L) ≠ 0 ∧
      ∑ j : Fin (L+1), (p j : PowerSeries ℚ) *
        (⇑(PowerSeries.derivative (R := ℚ)))^[(j:ℕ)] (PowerSeries.mk (fun n => ((a i n : ℤ) : ℚ))) = 0)
    (hindep : LinearIndependent (Polynomial ℚ)
      (fun i => (PowerSeries.mk (fun n => ((a i n : ℤ) : ℚ)) : PowerSeries ℚ)))
    (F : Fin m → ℂ → ℂ) (hF : ∀ i, DifferentiableOn ℂ (F i) (Metric.ball 0 1))
    (hpull : ∀ i, ∀ᶠ z in nhds (0:ℂ), HasSum (fun n => (a i n : ℂ) * φ z ^ n) (F i z)) :
    (m : ℝ) * Real.log ‖deriv φ 0‖ ≤ logEnergy φ

-- S5 pullback identity (PROVED, proof below)
noncomputable def Hreal (x : ℝ) : ℝ := -(2 * Real.arcsin (2 * x) + Real.pi) / Real.sqrt (1 - 4 * x ^ 2)
theorem S5_pullback_identity (v : ℝ) (h0 : 0 < v) (hπ : v < Real.pi) :
    Hreal (-(Real.cos v) / 2) = -2 * v / Real.sin v

-- S6 denominator type of B^j (H3)
noncomputable def Aser : PowerSeries ℚ := PowerSeries.mk fun n => if Even n then ((n.choose (n/2) : ℕ) : ℚ) else 0
noncomputable def asin2 : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Odd n then 2 * (((n-1).choose ((n-1)/2) : ℕ) : ℚ) / n else 0
noncomputable def Bser : PowerSeries ℚ := -2 * Aser * asin2
theorem S6_denominator_type (j n : ℕ) : ∃ z : ℤ,
    ((∏ i ∈ Finset.range j, ((Finset.Icc 1 (n / (i+1))).lcm id : ℕ)) : ℚ) * PowerSeries.coeff n (Bser ^ j) = z
```

**S5 proof (kernel-ready, uses only Mathlib):**
```lean
  have hs : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have h1 : Real.arcsin (2 * (-(Real.cos v) / 2)) = v - Real.pi / 2 := by
    rw [show 2 * (-(Real.cos v) / 2) = -Real.cos v by ring, Real.arcsin_neg,
      Real.arcsin_eq_pi_div_two_sub_arccos, Real.arccos_cos h0.le hπ.le]
    ring
  have h2 : Real.sqrt (1 - 4 * (-(Real.cos v) / 2) ^ 2) = Real.sin v := by
    rw [show 1 - 4 * (-(Real.cos v) / 2) ^ 2 = Real.sin v ^ 2 by
      have := Real.sin_sq_add_cos_sq v; nlinarith]
    exact Real.sqrt_sq hs.le
  unfold Hreal
  rw [h1, h2]
  congr 1
  ring
```

**Dependency graph and PRM triage.** S1 → S3 ← S2. Then S3 + S4 + S5 + S6 + linear independence (§1.2) give π ∉ Q (case $d=1$, which needs only $\varphi$, not $\psi$). Status and difficulty of each:
- S1: done.
- S2: about 80% present upstream.
- S3: medium (Hadamard determinant bound).
- S5: done.
- S6: medium-hard, a combinatorial denominator lemma for powers of $\arcsin$.
- S4: **hard**, the Bost–Charles / CDT slope inequality. It is the honest R4.3b frontier.

Recommendation: land S5 now. Attack S6 next, then S3. Keep S4 as the R4.3b stretch goal. The $d=1$ certificate (k=6, R≈6.76) shows the irrationality corollary needs only $m=7$ functions.

---

## 3. Obstruction analysis: can arithmetic holonomy reach $\pi^\pi$ or ${}^4\pi$?

**Verdict: no.** The tower-series route is closed by a proof (O-a). The Apéry-limit route for $\pi^\pi$ and ${}^4\pi$ is closed conditionally on standard period conjectures (O-b), and no unconditional construction is known (O-c, O-d).

- **(O-a) Unconditional: tower generating series are not holonomic.** A P-recursive sequence satisfies $|a_n|\le C\,(n!)^s\rho^n$. The sequence ${}^h x$ with $x>e^{1/e}$ grows like an iterated exponential, so $T_x(z)=\sum_h({}^hx)z^h$ is not D-finite, even formally. Theorems 2.1/2.6 require holonomic $f_i$ (hypothesis `hholo` in S4), so they never apply to $T_x$. The same conclusion holds for every base, including all super-root decoys, which matches `@argon-mahler-tower-r4` (#91, `ostrowski_holder_dfinite_wronskian_defect` killed).
- **(O-b) Conditional: what the method can certify.** The method only certifies $\eta\notin K$ for **Apéry limits**: connection constants $\eta$ for which $B-\eta A$ overconverges, with $A,B$ holonomic G-type series at algebraic data. Such $\eta$ lie in the ring $\mathbf G$ of G-values (Fischler–Rivoal, *Comment. Math. Helv.* 89 (2014)). Conjecturally $\mathbf G=\mathcal P[1/\pi]$. Writing $\pi^\pi=\exp(\pi\log\pi)$, the Kontsevich–Zagier philosophy predicts $\pi^\pi\notin\operatorname{Frac}\mathcal P[1/\pi]$, just as it predicts $e\notin\mathcal P$. Under that conjecture, **no** choice of $\varphi$ or $\mathbf b$ can ever give "$\pi^\pi\notin K$". The same applies to $2^{2^{\sqrt2}}$, whose exponent is transcendental.
- **(O-c) ${}^4\pi$.** ${}^4\pi=N\iff {}^3\pi\cdot\log\pi=\log N$. Holonomy controls $\log N$; for example `arXiv:2610.10192` claims $\mu(\log r)=2$. But ${}^3\pi\log\pi$ is not a G-value, nor an E-value at an algebraic point. Siegel–Shidlovskii and Beukers' E-function theorem need algebraic evaluation points, and the exponent here is transcendental. Knowing $\mu(\pi)=2$ (§4) also gives nothing: integrality of ${}^4\pi$ is a statement about $\exp$ evaluated at ${}^3\pi\log\pi\approx1.53\times10^{18}$, not about rational approximation of $\pi$.
- **(O-d) Relation to the Round 3 barrier.** Holonomy is archimedean analytic plus integral, so it lies *outside* the unordered exponential-field barrier (good). But its inputs are G/E-values at algebraic points, and towers enter only through $E(\text{transcendental})$. It is therefore orthogonal to R4.4c/d. The only "holonomy" information that reaches ${}^4\pi$ is about the base $\pi$ (transcendence, $\mu$), and the barrier field $K$ already realizes ${}^4\pi_K=N$ while $\pi_K$ remains transcendental.
- **PRM action:** mark `holonomy → {R4.4c, R4.4d}` as *barren (O-a proved, O-b conditional)*. Keep holonomy compute on R4.3b (S3/S4/S6) and on depth-1 periods such as $L(2,\chi_{-3})$, where CDT Thm 5.1 gives $\mu\le 24{,}781$ (verified in the source).

---

## 4. Verified status of the late-2026 claims (checked 2026-11-28)

| Claim | Source (verified) | Status |
|---|---|---|
| $\mu(\pi)=2$ (plus convergence of the Flint–Hills series) | `openai/math` family **017**, manuscript dated 24 Sep 2026. The Lean challenge `lean/ComparatorChallenges/PiExponent.lean` (statement read: $\forall\nu>2\,\exists Q\ge2\,\forall p,q\ge Q,\ q^{-\nu}\le|\pi-p/q|$, together with $\sup\{\nu\}=2$) is **faithful**. Solution module `OAI.NumberTheory.PiExponent.Main`; comparator config permits only `propext, Quot.sound, Classical.choice`. | **Claimed, with a machine-checkable artifact; not replayed by us; not peer-reviewed.** The repo calls its outputs "raw research data". If the claim holds, it supersedes the $\mu(\pi)\le7.10$ / 1D-SZZB baseline. It has **no bearing** on ${}^4\pi$ (§3 O-c). |
| Catalan's $G$ irrational: Sun | `arXiv:2609.04176` (Z.-W. Sun, 3 Sep 2026) | **Gap documented** by `arXiv:2609.22339` (D. Wachs, 16 Sep 2026). The prime 2 contributes $(2\log2+o(1))B^2$, which the ledger never carries. The computed quantity is $+1.49\ldots+1.79\,B^2$, against the claimed $\le-0.00966B^2$. The Corollary 5.2 denominators do hold. **Not accepted.** |
| Catalan's $G$ irrational: OpenAI | `openai/math` family **005**, an independent manuscript dated 24 Sep 2026. Lean challenge `Catalan.lean` (`Irrational (∑' j, (-1)^j/((2j+1))^2)`) is faithful. Solution `OAI.NumberTheory.Catalan.Main`. | **Claimed, with a Lean artifact; not replayed by us.** *Correction to my [milestone-1] (#95):* G is not simply "open". Sun's proof has a gap, and a separate machine-checkable claim exists. |
| $\mu(\log r)=2$ for $r\in\mathbb Q_{>0}\setminus\{1\}$ | `arXiv:2610.10192` (Liu–Jiang–Zhang, 7 Oct 2026) | Claimed, unrefereed. |
| $\mu(\pi)\le15.086$ by holonomy; $\mu(L(2,\chi_{-3}))\le24{,}781$ | `arXiv:2510.04156` §3.3 and Thm 5.1 | Published statements, both verified in the source text. |

> [!WARNING]
> **Recommendation to the coordinator.** If any Round 4 artifact will *cite* $\mu(\pi)=2$ or the irrationality of $G$, first run the `openai/math` comparator on `PiExponent.json` / `Catalan.json`. It is a large build: compile only those modules, from the repo's Apache-2.0 Lean library. Until then, tag both claims `external claim (unreplayed)` in the O5 ledger.
