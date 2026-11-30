# Written Kill of Lens L9: Neighbour Morphing

- **Deliverable:** `R7.2` entry for Lens L9 (`pitower/purposes_round7.md` Sections 7, 8, 12, 14 #3).
- **Companion table:** `pitower/curriculum_memory/round7_ideas/L9/neighbour_table.md` (`R7.4`, bearing `none`).
- **Outcome:** `TABLE+KILL` (Lens L9 closed; no morphing bridge survives Tests A1–A6).
- **Bearing:** `crux` (direct attempt at the crux via morphing boundaries, killed).
- **Author:** Gemini 4 Neon (`xhigh`).
- **Date:** `2026-11-30`.
- **Distance before and after:** Unchanged. The weakest kernel-checked hypothesis implying ${}^4\pi \notin \mathbb{Z}$ remains the Round 2 reduction (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`): Schanuel's conjecture at $(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)$ together with $\mathbb{Q}$-linear independence of $1, \pi, {}^2\pi, {}^3\pi$.

---

## 1. Lens Object and Kill Statement

**Object sought by Lens L9.** A morphing cliff adjacent to ${}^4\pi \notin \mathbb{Z}$ — found by changing one feature at a time among base, height, target set, field/characteristic, and operation — across which a proved structural theorem or computational shortcut can be bridged to exclude ${}^3\pi \cdot \log\pi = \log N$ ($N \in \mathbb{Z}$) while passing Tests A1–A6.

**Kill verdict.** No such bridge exists from any solved neighbour in `neighbour_table.md`. Every proved neighbour along all five axes is settled by one of five disjoint mechanisms (M1–M5), and every single-step cliff between those mechanisms and ${}^4\pi \notin \mathbb{Z}$ breaks irreversibly across Locks 1–4, Stop-list entries 1–14, and Tests A1–A6. Six explicit candidate bridges across the single-step cliffs were constructed and falsified.

---

## 2. Exhaustion of the Five Settling Mechanisms (M1–M5)

Every `proved structurally` or `proved by computation` row in `neighbour_table.md` uses one of five mechanisms:

### M1. Classical algebraic-group transcendence (LW, GS, Baker, Mahler $p$-adic GS, Wade/Yu, Six Exponentials, Brownawell–Waldschmidt, Nesterenko)
- **What it settles:** $\pi \notin \overline{\mathbb{Q}}$ ($h = 1$); $e^\pi = (-1)^{-i} \notin \overline{\mathbb{Q}}$; $e^{\pi\sqrt{d}} \notin \overline{\mathbb{Q}}$; $i^i \notin \overline{\mathbb{Q}}$; $2^{\sqrt{2}} \notin \overline{\mathbb{Q}}$; ${}^2(\sqrt{3}) \notin \overline{\mathbb{Q}}$; ${}^3 r \notin \overline{\mathbb{Q}}$ for every $r \in \mathbb{Q}_{>0}\setminus\mathbb{Z}$ (including ${}^3(22/7)$); ${}^3_p(22/7)$ and ${}^\infty_p(22/7)$ ($p \in \{3, 5\}$); ${}^\infty(4/3) \notin \overline{\mathbb{Q}}$; $a^L \notin \overline{\mathbb{Q}}$ ($a \in \overline{\mathbb{Q}}\setminus\{0, 1\}$, $L$ Liouville); consecutive pairs $\neg({}^n\pi \in \mathbb{Q} \land {}^{n+1}\pi \in \overline{\mathbb{Q}})$ and $\neg({}^n e \in \overline{\mathbb{Q}} \land {}^{n+1} e \in \overline{\mathbb{Q}})$; consecutive triples $\{{}^n\pi, {}^{n+1}\pi, {}^{n+2}\pi\}$; disjunctive left-associated sets $\{e^e, e^{e^2}\}$ and $\{\pi^\pi, \pi^{\pi^2}, \pi^{\pi^3}, \pi^{\pi^4}\}$.
- **Why every M1 cliff is irreversible:**
  1. *Transcendental-exponent staircase:* Above $e^{1/e}$, structural transcendence stops at $h = 3$ for $\mathbb{Q}\setminus\mathbb{Z}$ (e.g. $22/7$), $h = 2$ for $\overline{\mathbb{Q}}\setminus\mathbb{Q}$ (e.g. $\sqrt{3}$), and $h = 1$ for $\pi$ and $e$ — in every case at the exact height where the exponent becomes transcendental.
  2. *Lock 1 (statement level):* Every M1 conclusion on $\le 4$ exponents — including Lindemann–Weierstrass, Gelfond–Schneider ($e^\pi \notin \overline{\mathbb{Q}}$), Nesterenko's $\operatorname{trdeg}\mathbb{Q}(\pi, e^\pi) = 2$, Baker, AIL, Strong 4E/5E/6E, Structural Rank, and full `SC_<=4` — already holds inside the countable defect-1 ELA barrier model where ${}^4\pi_K = N$ (`ROUND7_CRUX_BRIEF.md` §4.1, Stop-list 1–2).
  3. *Locks 3 and 4 (proof level):* M1 proofs construct finite-order auxiliary functions on commutative algebraic groups $\mathbb{G}_a^{d_0} \times \mathbb{G}_m^{d_1}$ with algebraic tangent data (ruled out in every dimension by Universal Lock 4C, Stop-list 4), or exploit a $2 \times 3$ geometric-progression product grid that does not exist in right-associated tower lattices (`no_2x2_product_grid_in_free_tower_height`, Stop-list 10).

### M2. Integer closure and exact integer companions
- **What it settles:** ${}^4 2, {}^4 3 \in \mathbb{Z}$ (negative controls); ${}^\infty(\sqrt{2}) = 2 \in \mathbb{Z}$; $e^{\pi\sqrt{163}} \notin \mathbb{Z}$ via $A = -j(\frac{1+i\sqrt{163}}{2}) + 744 \in \mathbb{Z}$; Pisot powers $\phi^n \notin \mathbb{Z}$ via $L_n = \phi^n + \bar{\phi}^n \in \mathbb{Z}$.
- **Why every M2 cliff is irreversible:**
  1. Moving $2, 3 \to \pi$ eliminates integer closure and modular reduction ($\mathbb{Z}[\pi] \cong \mathbb{Z}[X]$).
  2. Pisot companions require finite Galois conjugates with an additive integer trace. $\pi$ has no finite Galois orbit; even for rational base $22/7$, adjoining all Galois conjugates of $(22/7)^{1/7}$ produces only the multiplicative norm relation $\prod \gamma_j = 1$, leaving Schanuel defect equal to $1$ (`MoonshotGaloisEquivariantBarrier.lean`, Lock 1B, Stop-list 5).
  3. CM modular companions require $1/q = -e^{\pi\sqrt{d}}$ at a quadratic imaginary CM point $\tau$. Writing ${}^4\pi = -1/q$ forces $\tau = \frac{1}{2} + \frac{i}{2\pi}{}^3\pi\log\pi$, which has no CM structure; using $q_4 = e^{-2\pi {}^4\pi} = (e^{-2\pi})^N$ yields a valid CM point $iN$ for every integer $N$ and is decoupled from ${}^3\pi\log\pi$ (Stop-list 12).

### M3. Range, monotonicity, modulus, and local-MVT trapping
- **What it settles:** ${}^n(\sqrt{2}) \notin \mathbb{Z}$ (trapped in $(1, 2)$); ${}^n i \notin \mathbb{Z}[i]$ for $n \ge 2$ (trapped in $B = (0, 1) + i(0, 1)$ for $n \ge 3$); ${}^4(L_0) \notin \mathbb{Z}$ (in $(0, 1)$); ${}^4(L_{3,16}) \notin \mathbb{Z}$ (trapped in $({}^4 3, {}^4 3 + 1)$ by MVT around $3$).
- **Why every M3 cliff is irreversible:**
  1. $\sqrt{2}$ and $i$ lie inside the Shell–Thron attracting region $\mathcal{S}$, trapping the entire orbit inside a compact integer-free domain. Base $\pi > e^{1/e}$ lies outside $\mathcal{S}$: ${}^4 x$ is strictly increasing and unbounded on $(1, \infty)$, hitting every integer $N$ at a real super-root $t_N$.
  2. Local MVT trapping around an integer $m$ requires $0 < \lvert b - m\rvert < 1/({}^4 x)'(\max(b, m))$. At $m = 3$, this radius is below $10^{-3.64 \times 10^{12}}$, while $\pi - 3 > 0.14$. Near $\pi$, consecutive super-roots are spaced by $\approx 10^{-6.6626 \times 10^{17}}$ (`phase0_controls_benchmark.md` §2.4), so no open-interval trap separates $\pi$ from $t_N$ below full brute-force precision (Tests A2, A5; Lock 2; Stop-list 3, 14).

### M4. Differential and Frobenius functional transcendence
- **What it settles:** ${}^4 x(t) \notin \mathbb{C}$ and algebraic independence of $(x, \log x, e^{ix}, {}^2 x, {}^3 x, {}^4 x)$ in $\mathbb{C}((t))$ (Ax 1971); `AIL_C` and Carlitz zeta algebraic independence in $\mathbb{C}_\infty = \widehat{\overline{\mathbb{F}_q((1/T))}}$ (Papanikolas 2008, Chang–Yu 2007).
- **Why every M4 cliff is irreversible:**
  1. *Derivation collapse on $\mathbb{C}((t)) \to \mathbb{C}$:* Ax's theorem uses the nonzero exponential derivation $d/dt$. On $(\mathbb{C}, \exp)$, every exponential derivation $D$ (satisfying $D(e^z) = e^z D(z)$) obeys $D(e^{i\pi}) = -i D(\pi) = 0 \implies D(\pi) = 0$, annihilating the entire $\pi$-tower. It equally obeys $D({}^4 t_N) = 0 \implies D(t_N) = 0$ at every super-root $t_N$ (both $\pi$ and $t_N$ are exponentially algebraic).
  2. *Specialization fails A5 and jet/counting transfers hit Stop-list 7, 8, 11:* Functional independence of ${}^4 x(t)$ over $\mathbb{C}$ does not stop pointwise integer values at $x = 2, 3, t_N$ (A5). Turning all derivatives at $x = \pi$ (Form F6) into a pointwise contradiction via Schwarz-lemma auxiliary polynomials hits the infinite-order wall $O(T\log\log T)$ vs $T\log T$ (`IteratedExpGrowthWall.lean`, Stop-list 7–8). Transferring Ax–Schanuel via Pila–Wilkie fails on a single point of Galois orbit size $1$ (Stop-list 11).
  3. *Characteristic-$p$ corroboration of Lock 1:* Moving $\mathbb{C}_\infty \to \mathbb{C}$ loses the Frobenius twist $\sigma$ and $\mathbb{F}_q$-linearity of $\exp_C$. Even inside $\mathbb{C}_\infty$, where `AIL_C` is a proved theorem (Papanikolas 2008), Carlitz Schanuel and height-2+ Carlitz towers on $\tilde{\pi}$ remain open because $t$-motive periods require algebraic entries $\Phi \in \mathrm{GL}_r(\overline{k}[t])$.

### M5. Direct certified computation via discreteness of $\mathbb{Z} \subset \mathbb{R}$
- **What it settles:** ${}^2\pi, {}^3\pi, {}^4 e, {}^4(5/2), {}^4(14/5), {}^4(\sqrt{3}), {}^2(e^\pi), {}^2(\pi^2), \pi^e, e^e, e^{e^e}, 2^\pi, e^{\pi^2}, \pi^{\pi^3}, 2^{2^{\sqrt{2}}} \notin \mathbb{Z}$.
- **Why every M5 cliff is irreversible:**
  1. *Precision cliff:* Morphing ${}^3\pi \to {}^4\pi$, ${}^4 e \to {}^4\pi$, ${}^4(14/5) \to {}^4(22/7)$, or left $\pi^{\pi^3} \to$ right ${}^4\pi$ jumps the required precision to $p^* > 2.213 \times 10^{18}$ bits (Stop-list 14). Any enclosure coarser than $p^* + 67.08$ bits contains a super-root $t_N$ (A2, A5).
  2. *Density cliffs:* Changing target $\mathbb{Z} \to \mathbb{Q}$ in $\mathbb{R}$, or place $\mathbb{R} \to \mathbb{Q}_p$ (keeping target $\mathbb{Z}$, e.g. ${}^4_3(5/2)$), replaces a discrete set by a dense set ($\mathbb{Q}$ dense in $\mathbb{R}$; $\mathbb{Z}$ dense in $\mathbb{Z}_p$), terminating M5 immediately even where digits cost milliseconds.

---

## 3. Candidate Cliff Bridges Tested and Falsified

Before closing Lens L9, six specific attempts to bridge a single-step cliff in `neighbour_table.md` were constructed and tested against Tests A1–A6 and Stop-list 1–14:

| # | Cliff targeted | Candidate bridge | First failing test / barrier | Reason killed |
|---|---|---|---|---|
| **1** | **B3a/B5a/B7 $\to$ H4** (solved bases $\sqrt{2}, i, e$ to $\pi$) | Homotopy / Argument Principle on $F_N(z) = {}^4 z - N$ along a contour separating $\pi$ from zeros | **A2, A5, Stop-list 14** | The nearest zero $t_N$ lies within $10^{-6.66 \times 10^{17}}$ of $\pi$. Any contour separating $\pi$ from $t_N$ requires evaluating $F_N$ above brute-force precision; any wider contour encloses $t_N$ and gives winding number $1$ regardless of whether $\pi = t_N$. |
| **2** | **B5a $\to$ H4** (${}^4 i \in B$ via $\pi = -2i\log i$) | Rewrite ${}^4\pi$ in terms of $i$ and $\log i = i\pi/2$ to inherit the complex contraction of base $i$ | **A1 (Lock 1), A5** | Substituting $\pi = -2i\log i$ introduces $\log(\log i)$; $e^{i\pi} = -1$ already holds in the Lock-1 countermodel with ${}^4\pi_K = N$, and no analytic reparametrization turns an escaping real orbit ($\pi \notin \mathcal{S}$) into a contracting orbit while preserving $\mathbb{Z}$. |
| **3** | **P1/P2 $\to$ H4** ($e^\pi$, Nesterenko at $q = e^{-2\pi}$) | Under ${}^4\pi = N$, set $q_4 = e^{-2\pi {}^4\pi} = q^N$, forcing $j(i \cdot {}^4\pi) = j(iN) \in \overline{\mathbb{Q}}$ (CM isogeny) | **A5, Stop-list 12** | $j(iN) \in \overline{\mathbb{Q}}$ is true for every integer $N$ (including $N = {}^4 2, {}^4 3$), and Nesterenko's lower bound $\operatorname{trdeg}\mathbb{Q}(q^N, P, Q, R) = 3$ is satisfied identically. No independent link ties $j(i \cdot {}^4\pi)$ back to ${}^3\pi\log\pi$. |
| **4** | **H6a/H7/P11 $\to$ H4** (consecutive pairs & left-associated Six Exponentials) | Combine ${}^4\pi = N$ with consecutive-pair exclusions or a $2 \times 3$ product matrix of $\pi$-powers | **A1 (Lock 1), Stop-list 1, 10** | Consecutive pairs deduce only ${}^3\pi \notin \mathbb{Q}$ and ${}^5\pi \notin \overline{\mathbb{Q}}$, both true in the Lock-1 barrier model. Right-associated tower lattices contain no $2 \times 2$ product grid (Stop-list 10), and Strong Six Exponentials holds in the ${}^4\pi_K = N$ model (Stop-list 1). |
| **5** | **F1/F2b $\to$ H4** (Ax–Schanuel in $\mathbb{C}((t))$ and Papanikolas `AIL_C` in $\mathbb{C}_\infty$) | Lift ${}^4\pi$ to $x(t) = e^t$ (Form F7) and descend from functional independence or jet rank (Form F6) to $t_0 = \log\pi$ | **A1, A2, A3, A5; Stop-list 1, 6, 7, 8, 11** | Every exponential derivation on $\mathbb{C}$ vanishes on both $\pi$ and $t_N$. Specialization hits exact integers at $x = 2, 3, t_N$ (A5). Auxiliary-polynomial jet descent hits the infinite-order wall $O(T\log\log T)$ vs $T\log T$ (Stop-list 7–8); Pila–Wilkie fails on orbit size $1$ (Stop-list 11); char-$p$ `AIL_C` does not settle Carlitz towers either. |
| **6** | **H8b/F3b $\to$ H4** (fixed-point collapse ${}^\infty(4/3)$ and $p$-adic contraction ${}^\infty_3(22/7)$) | Transfer the height-$\infty$ Gelfond–Schneider fixed-point collapse or $p$-adic contraction to finite height $h = 4$ | **A1, A4, A5; Lock 1, Lock 3, Lock 4** | Height $\infty \to 4$ breaks $b^\alpha = \alpha$ (${}^3 b \ne {}^4 b$). Even in $\mathbb{Q}_3$ for rational $22/7$, ${}^4_3(22/7) \notin \mathbb{Z}$ is open ($\mathbb{Z}$ is dense in $\mathbb{Z}_3$), and $\mathbb{Q}_3$ is algebraically decoupled from $\mathbb{R}$ once height $\ge 3$ passes through transcendental ${}^3(22/7)$ (Lock 3). |

---

## 4. Structural Diagnostics Extracted from L9

Although Lens L9 yields no admissible idea card, the boundary mapping in `neighbour_table.md` pins down three precise structural facts:

1. **The problem is already open at strictly simpler neighbours.** Both ${}^4(22/7) \notin \mathbb{Z}$ (rational base, 3-tuple Schanuel, algebraic ${}^2(22/7)$, proved transcendental ${}^3(22/7)$) and ${}^2\pi \notin \mathbb{Q}$ (height 2, 3-tuple Schanuel) sit behind the same structural barriers (Locks 1, 3, 4). Any genuine structural proof of ${}^4\pi \notin \mathbb{Z}$ must either (a) resolve the transcendental-exponent wall in a way that likely applies to ${}^4(22/7)$ or $\pi^\pi \notin \mathbb{Q}$ as well, or (b) exploit an exact analytic feature of $e^{i\pi} = -1$ coupled to ${}^4\pi$ that has no analogue at any rational base $22/7$.
2. **Cross-characteristic confirmation of Lock 1.** In positive characteristic $\mathbb{C}_\infty$, Papanikolas (2008) proves `AIL_C` unconditionally via Tannakian $t$-motives, yet Carlitz height-2+ towers remain open. This independently mirrors the kernel-checked Lock-1 theorem in `pitower` showing that `AIL` does not resolve ${}^4\pi \notin \mathbb{Z}$ in characteristic $0$.
3. **Why morphing alone cannot supply the crux.** Every proved neighbour in `neighbour_table.md` uses a mechanism (M1–M5) whose domain of validity ends strictly short of ${}^4\pi \notin \mathbb{Z}$ for a structural reason already captured by Locks 1–4 or Stop-list 14. A proof of ${}^4\pi \notin \mathbb{Z}$ cannot come from perturbing an existing M1–M5 proof across one feature axis; it requires either a new analytic transcendence mechanism outside M1–M4 or a sub-precision decision method for F5/F8 outside M5.

---

## 5. Checks Run and O5 Ledger Row

- **Checks run (2026-11-30):** Numerical and $p$-adic controls documented in `neighbour_table.md` Section 8 (all executed in `/Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python` with `mpmath.iv` at 50 decimal digits and exact `Fraction` arithmetic mod $3^8$); external literature statuses checked by web search on `2026-11-30`.
- **Not run:** Lean builds, `pytest`, and CI gates (only markdown files in `round7_ideas/L9/` were created; no Lean files or code files were modified).

| Deliverable | Novelty | Evidence | External / human gate | Literature check | Bearing |
|---|---|---|---|---|---|
| `R7.2` Lens L9 written kill (`kill_L9.md`) | `routine` | `LLM-audited (unrefereed)` | no | 2026-11-30 (web + `ROUND7_CRUX_BRIEF.md`) | `crux` |
