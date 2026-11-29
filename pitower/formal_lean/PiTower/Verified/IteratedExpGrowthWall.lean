import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import PiTower.Verified.FunctionalTowerAndModularDenom

/-!
# Tower Differential Jet Ring & Infinite-Order Growth Wall in the `u`-Chart
(`PiTower.Verified.IteratedExpGrowthWall`, Round 5 Track `R5.7d`)

Kernel-checked version of Part 3 of `WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md` (Sections 4.2-4.5)
for the entire functions of the `u`-chart `u = log z`, `z = e^u`:

* `towerU 0 u = u`, `towerU 1 u = e^u = z`, `towerU 2 u = e^{u e^u} = z^z`,
  `towerU 3 u = e^{u · towerU 2 u} = ^3 z`, `towerU 4 u = e^{u · towerU 3 u} = ^4 z`,
  built from the complex tetration recursion `tetU 0 = 1`, `tetU (n + 1) u = exp (u * tetU n u)`.

Contents.

1. **Entirety and the real bridge.** `differentiable_towerU`, `contDiff_towerU` (every order `n`),
   and `tetU_ofReal_log` / `towerU_ofReal_log_eq_tetration`: for real `x > 0`,
   `towerU j (log x) = tetration x j` for `j = 1, 2, 3, 4` (`PiTower.tetration`, `Real.rpow`).
   `o3_bridge_needs_pos_base` shows `x > 0` is needed (`x = -1`).
2. **Unconditional functional algebraic independence over `ℂ`.** `algIndep_towerUSix`
   (`u, e^u, e^{u e^u}, ^3 z, ^4 z, e^{i e^u}`) and `algIndep_towerU`, obtained by restricting to
   `u = log x`, `x > 1`, from `FunctionalTowerAndModularDenom.algIndep_functionalTowerSix`.
   This discharges the independence assumption of audit Section 4.2.
3. **Universal `ℤ`-polynomial jet ring.** A derivation `towerDer` on `MvPolynomial (Fin 5) ℤ`
   (`X 0 ↦ 1`, `X 1 ↦ X 1`, `X 2 ↦ X 2 * (X 1 + X 0 * X 1)`, ...) with
   `iteratedDeriv n (towerU j) = fun u => aeval (towerU · u) (towerJetPoly n j)` for all `n`, `j`
   (`towerU_iteratedDeriv_eq`, `towerU_jet_universal`), proved through a general closure lemma
   `iteratedDeriv_aeval_of_closed` for any family closed under `d/du`.
4. **Two true negatives for growth-blind jet counts.**
   * `towerU_jet_at_period`: at the period points `u_k = 2 π i k` (`k : ℤ`) all `towerU j` with
     `j ≥ 1` equal `1`, so for each `n`, `j` there is ONE `Q : ℤ[X]`, independent of `k`, with
     `iteratedDeriv n (towerU j) u_k = Q(u_k)`; every jet lies in `ℤ[u_k]`
     (`towerU_jet_at_period_mem_adjoin`). Five algebraically independent entire functions, closed
     under `d/du`, have all jets in a ring of transcendence degree `≤ 1` at infinitely many points.
   * `towerU_jet_superroot_indistinguishable`: at `u = log t` for a real super-root `t ∈ (1, 2)`
     with `^4 t = 10` (`exists_superroot_ten`), the jets are the SAME universal polynomials, now
     evaluated at `(log t, t, t^t, ^3 t, 10)`; the jet laws alone cannot separate `π` from `t`.
5. **Infinite-order Cauchy versus Schwarz growth wall.**
   * `norm_towerU_two_shift` and `norm_towerU_two_le_on_disc`: the maximum of `|towerU 2|` on
     `|u - log π| ≤ R` is `exp ((log π + R) π e^R)`, attained at `u = log π + R`;
     `norm_towerU_two_le_three_shift`, `norm_towerU_three_le_four_shift` for the higher levels.
   * `towerU_no_smallness` (audit Lemma 4.1): `R^T ≤ T! · exp ((log π + R) π e^R)`. Honest framing:
     `o3_exp_no_smallness` shows the finite-order `e^R` satisfies the same inequality, so this
     inequality alone is NOT order-sensitive.
   * Also NOT order-sensitive by themselves: `tendsto_growth_wall_rate` (`(T / (e log T))^T → ∞`)
     and its consequence `towerU_no_smallness_uniform` (for every `C`, eventually
     `C R^T ≤ T! M(R)` for all `R`). For `e^u` the infimum over `R` of `T! e^R / R^T` is attained
     at `R = T` and is about `√(2 π T) → ∞`, so the bare divergence holds for finite order too.
   * The order-sensitive statements are the RATES: the logarithmic gain cap `log_gain_cap`
     (`S log R - D e^R ≤ S log log (S/D)` for `S/D ≥ e`, all `R > 0`), its Schwarz form
     `schwarz_gain_cap`, and the finite-order O3 witness `o3_finite_order_exceeds_cap`
     (`S log R - D R` at `R = S/D` exceeds the cap); and the uniform Cauchy ratio bound
     `towerU_growth_wall` (`(T / (e log T))^T ≤ T! M(R) / R^T` for all `R > 0`, `T ≥ 3`) together
     with `o3_wall_separates_finite_order` (for large `T`, the `e^u` ratio at `R = T`, which is
     at most `e^T`, is smaller than the tower ratio at every `R`).

O5. Novelty: `first formalization` (Lean 4) of these elementary statements; the mathematics is
routine (`exp` growth, Taylor series of `exp`, `log y ≤ y - 1`). Evidence class: `Lean kernel` for
exactly the stated theorems. Audit Section 4.7 still applies: "no auxiliary construction can work"
is NOT a theorem here; these are the kernel-checked ingredients of that model.
-/

namespace PiTower.IteratedExpGrowthWall

open Filter Topology Polynomial

/-! ## Section 1: Definitions, Entirety & the Real Tetration Bridge -/

/-- Complex tetration in the `u`-chart: `tetU 0 u = 1`, `tetU (n + 1) u = exp (u * tetU n u)`,
so `tetU n u = ^n (e^u)`. -/
noncomputable def tetU : ℕ → ℂ → ℂ
  | 0 => fun _ => 1
  | n + 1 => fun u => Complex.exp (u * tetU n u)

theorem tetU_zero (u : ℂ) : tetU 0 u = 1 := rfl

theorem tetU_succ (n : ℕ) (u : ℂ) : tetU (n + 1) u = Complex.exp (u * tetU n u) := rfl

/-- The five entire `u`-chart tower functions `(u, z, z^z, ^3 z, ^4 z)` with `z = e^u`. -/
noncomputable def towerU : Fin 5 → ℂ → ℂ :=
  ![fun u => u, tetU 1, tetU 2, tetU 3, tetU 4]

theorem towerU_zero_apply (u : ℂ) : towerU 0 u = u := rfl

theorem towerU_one_apply (u : ℂ) : towerU 1 u = Complex.exp u := by
  simp [towerU, tetU]

theorem towerU_two_apply (u : ℂ) : towerU 2 u = Complex.exp (u * Complex.exp u) := by
  simp [towerU, tetU]

theorem towerU_three_apply (u : ℂ) : towerU 3 u = Complex.exp (u * towerU 2 u) := by
  simp [towerU, tetU]

theorem towerU_four_apply (u : ℂ) : towerU 4 u = Complex.exp (u * towerU 3 u) := by
  simp [towerU, tetU]

theorem differentiable_tetU (n : ℕ) : Differentiable ℂ (tetU n) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih => exact (differentiable_id.mul ih).cexp

theorem contDiff_tetU (m : WithTop ℕ∞) (n : ℕ) : ContDiff ℂ m (tetU n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact (contDiff_id.mul ih).cexp

/-- Each `towerU j` is entire. -/
theorem differentiable_towerU (j : Fin 5) : Differentiable ℂ (towerU j) := by
  fin_cases j
  · exact differentiable_id
  · exact differentiable_tetU 1
  · exact differentiable_tetU 2
  · exact differentiable_tetU 3
  · exact differentiable_tetU 4

/-- Each `towerU j` is `C^m` for every `m` (including `m = ⊤`). -/
theorem contDiff_towerU (m : WithTop ℕ∞) (j : Fin 5) : ContDiff ℂ m (towerU j) := by
  fin_cases j
  · exact contDiff_id
  · exact contDiff_tetU m 1
  · exact contDiff_tetU m 2
  · exact contDiff_tetU m 3
  · exact contDiff_tetU m 4

/-- **Real bridge.** For real `x > 0`, `tetU n (log x) = tetration x n`. -/
theorem tetU_ofReal_log {x : ℝ} (hx : 0 < x) (n : ℕ) :
    tetU n (Real.log x : ℂ) = (PiTower.tetration x n : ℂ) := by
  induction n with
  | zero => simp [tetU, PiTower.tetration_zero]
  | succ n ih =>
    rw [tetU_succ, ih, PiTower.tetration_exp_log hx n, Complex.ofReal_exp, Complex.ofReal_mul,
      mul_comm]

/-- **Real tetration bridge for the `u`-chart tower**: for real `x > 0`,
`towerU 0 (log x) = log x`, `towerU 1 (log x) = x`, `towerU 2 (log x) = x^x`,
`towerU 3 (log x) = ^3 x`, `towerU 4 (log x) = ^4 x`. -/
theorem towerU_ofReal_log_eq_tetration {x : ℝ} (hx : 0 < x) :
    towerU 0 (Real.log x) = (Real.log x : ℂ) ∧
    towerU 1 (Real.log x) = (x : ℂ) ∧
    towerU 2 (Real.log x) = ((x ^ x : ℝ) : ℂ) ∧
    towerU 3 (Real.log x) = (PiTower.tetration x 3 : ℂ) ∧
    towerU 4 (Real.log x) = (PiTower.tetration x 4 : ℂ) := by
  refine ⟨rfl, ?_, ?_, tetU_ofReal_log hx 3, tetU_ofReal_log hx 4⟩
  · have h := tetU_ofReal_log hx 1
    rw [PiTower.tetration_one] at h
    exact h
  · have h := tetU_ofReal_log hx 2
    rw [PiTower.tetration_two] at h
    exact h

/-- Value of `towerU j` at `log x` for `x > 0`, uniformly: `realTowerScale j x`. -/
theorem towerU_ofReal_log_eq_scale {x : ℝ} (hx : 0 < x) (j : Fin 5) :
    towerU j (Real.log x) = (FunctionalTowerAndModularDenom.realTowerScale j.1 x : ℂ) := by
  fin_cases j
  · rfl
  · exact tetU_ofReal_log hx 1
  · exact tetU_ofReal_log hx 2
  · exact tetU_ofReal_log hx 3
  · exact tetU_ofReal_log hx 4

/-- **O3 necessity of `x > 0` in the bridge.** At `x = -1`, `towerU 2 (log x) = 1` but the
real power `x ^ x = (-1)^(-1) = -1`. -/
theorem o3_bridge_needs_pos_base :
    towerU 2 (Real.log (-1)) ≠ (((-1 : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ) := by
  rw [Real.log_neg_eq_log, Real.log_one, Real.rpow_neg_one, towerU_two_apply]
  norm_num

/-! ## Section 2: Unconditional Functional Algebraic Independence over `ℂ` -/

/-- **Restriction principle.** If the restrictions `x ↦ F i (log x)` to `x > 1` form an
algebraically independent family over `ℂ`, then so do the functions `F i : ℂ → ℂ`. -/
theorem algIndep_of_log_restrict {ι : Type*} (F : ι → ℂ → ℂ) (g : ι → Set.Ioi (1 : ℝ) → ℂ)
    (hg : AlgebraicIndependent ℂ g)
    (hFg : ∀ i (x : Set.Ioi (1 : ℝ)), F i (Real.log x.1) = g i x) :
    AlgebraicIndependent ℂ F := by
  rw [algebraicIndependent_iff] at hg ⊢
  intro P hP
  apply hg P
  funext x
  have h := congrFun hP (Real.log x.1 : ℂ)
  rw [FunctionalTowerAndModularDenom.aeval_fun_apply, Pi.zero_apply] at h ⊢
  have hv : (fun i => g i x) = fun i => F i (Real.log x.1 : ℂ) :=
    funext fun i => (hFg i x).symm
  rw [hv]
  exact h

/-- The six `u`-chart functions `(u, z, z^z, ^3 z, ^4 z, e^{iz})` with `z = e^u`. -/
noncomputable def towerUSix : Fin 6 → ℂ → ℂ :=
  ![towerU 0, towerU 1, towerU 2, towerU 3, towerU 4,
    fun u => Complex.exp (Complex.I * Complex.exp u)]

/-- **Unconditional functional algebraic independence of `(u, e^u, e^{u e^u}, ^3 z, ^4 z,
e^{i e^u})` over `ℂ`** (entire functions of `u`), by restriction to `u = log x`, `x > 1`. -/
theorem algIndep_towerUSix : AlgebraicIndependent ℂ towerUSix := by
  let τ : Fin 6 → Fin 6 := ![2, 0, 3, 4, 5, 1]
  have hτ : Function.Injective τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  refine algIndep_of_log_restrict towerUSix
    (FunctionalTowerAndModularDenom.functionalTowerSix ∘ τ)
    (FunctionalTowerAndModularDenom.algIndep_functionalTowerSix.comp τ hτ) ?_
  intro i x
  have hx : (0 : ℝ) < x.1 := lt_trans zero_lt_one x.2
  have hb := towerU_ofReal_log_eq_tetration hx
  fin_cases i
  · exact hb.1
  · exact hb.2.1
  · rw [← PiTower.tetration_two] at hb
    exact hb.2.2.1
  · exact hb.2.2.2.1
  · exact hb.2.2.2.2
  · change Complex.exp (Complex.I * Complex.exp (Real.log x.1 : ℂ)) =
      Complex.exp (Complex.I * (x.1 : ℂ))
    rw [← Complex.ofReal_exp, Real.exp_log hx]

/-- **Unconditional functional algebraic independence of the five entire `u`-chart tower
functions `(u, e^u, e^{u e^u}, ^3 z, ^4 z)` over `ℂ`.** -/
theorem algIndep_towerU : AlgebraicIndependent ℂ towerU := by
  have h := algIndep_towerUSix.comp Fin.castSucc (Fin.castSucc_injective 5)
  have heq : towerUSix ∘ Fin.castSucc = towerU := by
    funext i
    fin_cases i <;> rfl
  rwa [heq] at h

/-- **O3 witness.** Adjoining a second copy of `e^u` destroys independence. -/
theorem o3_duplicate_exp_algDep :
    ¬ AlgebraicIndependent ℂ ![towerU 1, fun u : ℂ => Complex.exp u] := by
  intro h
  have hinj := h.injective
  have h01 : (![towerU 1, fun u : ℂ => Complex.exp u] : Fin 2 → ℂ → ℂ) 0 =
      ![towerU 1, fun u : ℂ => Complex.exp u] 1 := by
    funext u
    simp [towerU_one_apply]
  exact absurd (hinj h01) (by decide)

/-! ## Section 3: The Universal `ℤ`-Polynomial Differential Jet Ring -/

section Closure

variable {ι : Type*} (F : ι → ℂ → ℂ) (f : ι → MvPolynomial ι ℤ)

/-- **Closure lemma.** If each `F i` has derivative `aeval (F · u) (f i)` at every `u`, then for
every integer polynomial `P`, `u ↦ P(F u)` has derivative `(D P)(F u)`, where `D` is the
derivation of `MvPolynomial ι ℤ` sending `X i` to `f i`. -/
theorem hasDerivAt_aeval_of_closed
    (hF : ∀ i u, HasDerivAt (F i) (MvPolynomial.aeval (fun k => F k u) (f i)) u)
    (P : MvPolynomial ι ℤ) (u : ℂ) :
    HasDerivAt (fun v => MvPolynomial.aeval (fun k => F k v) P)
      (MvPolynomial.aeval (fun k => F k u) (MvPolynomial.mkDerivation ℤ f P)) u := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.derivation_C, map_zero]
    simp only [MvPolynomial.aeval_C]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, map_add,
      MvPolynomial.mkDerivation_X]
    convert hp.mul (hF i u) using 1
    ring

/-- **Iterated closure.** `iteratedDeriv n (u ↦ P(F u)) = u ↦ (D^n P)(F u)`. -/
theorem iteratedDeriv_aeval_of_closed
    (hF : ∀ i u, HasDerivAt (F i) (MvPolynomial.aeval (fun k => F k u) (f i)) u)
    (n : ℕ) (P : MvPolynomial ι ℤ) :
    iteratedDeriv n (fun v => MvPolynomial.aeval (fun k => F k v) P) =
      fun v => MvPolynomial.aeval (fun k => F k v) ((⇑(MvPolynomial.mkDerivation ℤ f))^[n] P) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext v
    rw [(hasDerivAt_aeval_of_closed F f hF _ v).deriv, Function.iterate_succ_apply']

end Closure

/-- `d/du (tetU (n + 1)) = tetU (n + 1) * (tetU n + u * d/du tetU n)`. -/
theorem hasDerivAt_tetU_succ {n : ℕ} {u d : ℂ} (h : HasDerivAt (tetU n) d u) :
    HasDerivAt (tetU (n + 1)) (tetU (n + 1) u * (tetU n u + u * d)) u := by
  have h2 := ((hasDerivAt_id u).mul h).cexp
  simp only [id, one_mul] at h2
  exact h2

/-- The derivative polynomials of the five tower functions:
`d/du X₀ = 1`, `d/du X_{j+1} = X_{j+1} * (X_j + X₀ * d/du X_j)` (with `X_0 ↦ 1` in the
`tetU 0` slot). -/
noncomputable def towerDerivPoly : Fin 5 → MvPolynomial (Fin 5) ℤ :=
  ![1,
    MvPolynomial.X 1,
    MvPolynomial.X 2 * (MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1),
    MvPolynomial.X 3 * (MvPolynomial.X 2 + MvPolynomial.X 0 *
      (MvPolynomial.X 2 * (MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1))),
    MvPolynomial.X 4 * (MvPolynomial.X 3 + MvPolynomial.X 0 *
      (MvPolynomial.X 3 * (MvPolynomial.X 2 + MvPolynomial.X 0 *
        (MvPolynomial.X 2 * (MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1)))))]

theorem hasDerivAt_tetU_one (u : ℂ) : HasDerivAt (tetU 1) (tetU 1 u) u := by
  have h := hasDerivAt_tetU_succ (n := 0) (hasDerivAt_const u (1 : ℂ))
  simpa [tetU] using h

theorem hasDerivAt_tetU_two (u : ℂ) :
    HasDerivAt (tetU 2) (tetU 2 u * (tetU 1 u + u * tetU 1 u)) u :=
  hasDerivAt_tetU_succ (hasDerivAt_tetU_one u)

theorem hasDerivAt_tetU_three (u : ℂ) :
    HasDerivAt (tetU 3)
      (tetU 3 u * (tetU 2 u + u * (tetU 2 u * (tetU 1 u + u * tetU 1 u)))) u :=
  hasDerivAt_tetU_succ (hasDerivAt_tetU_two u)

theorem hasDerivAt_tetU_four (u : ℂ) :
    HasDerivAt (tetU 4)
      (tetU 4 u * (tetU 3 u + u * (tetU 3 u * (tetU 2 u + u * (tetU 2 u *
        (tetU 1 u + u * tetU 1 u)))))) u :=
  hasDerivAt_tetU_succ (hasDerivAt_tetU_three u)

/-- Each tower function is differentiated by its universal derivative polynomial. -/
theorem hasDerivAt_towerU (j : Fin 5) (u : ℂ) :
    HasDerivAt (towerU j) (MvPolynomial.aeval (fun k => towerU k u) (towerDerivPoly j)) u := by
  have e : (MvPolynomial.aeval (R := ℤ) (fun k => towerU k u)) = MvPolynomial.aeval (R := ℤ)
      ![u, tetU 1 u, tetU 2 u, tetU 3 u, tetU 4 u] := by
    congr 1
    funext k
    fin_cases k <;> rfl
  rw [e]
  fin_cases j
  · simpa [towerDerivPoly, towerU] using hasDerivAt_id' u
  · simpa [towerDerivPoly, towerU] using hasDerivAt_tetU_one u
  · simpa [towerDerivPoly, towerU] using hasDerivAt_tetU_two u
  · simpa [towerDerivPoly, towerU] using hasDerivAt_tetU_three u
  · simpa [towerDerivPoly, towerU] using hasDerivAt_tetU_four u

/-- The universal derivation `d/du` of the tower jet ring `MvPolynomial (Fin 5) ℤ`. -/
noncomputable def towerDer : Derivation ℤ (MvPolynomial (Fin 5) ℤ) (MvPolynomial (Fin 5) ℤ) :=
  MvPolynomial.mkDerivation ℤ towerDerivPoly

/-- The universal `n`-th jet polynomial of `towerU j`. -/
noncomputable def towerJetPoly (n : ℕ) (j : Fin 5) : MvPolynomial (Fin 5) ℤ :=
  (⇑towerDer)^[n] (MvPolynomial.X j)

theorem towerDer_X (j : Fin 5) : towerDer (MvPolynomial.X j) = towerDerivPoly j :=
  MvPolynomial.mkDerivation_X ℤ towerDerivPoly j

theorem towerDer_X_two :
    towerDer (MvPolynomial.X 2) =
      MvPolynomial.X 2 * (MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1) := by
  rw [towerDer_X]
  rfl

/-- **Universal jet law.** For all `n`, `j`: `iteratedDeriv n (towerU j)` is the universal integer
polynomial `towerJetPoly n j` evaluated at `(towerU 0 u, ..., towerU 4 u)`. -/
theorem towerU_iteratedDeriv_eq (n : ℕ) (j : Fin 5) :
    iteratedDeriv n (towerU j) =
      fun u => MvPolynomial.aeval (fun k => towerU k u) (towerJetPoly n j) := by
  have h := iteratedDeriv_aeval_of_closed towerU towerDerivPoly hasDerivAt_towerU n
    (MvPolynomial.X j)
  simp only [MvPolynomial.aeval_X] at h
  exact h

/-- **Universal `ℤ`-polynomial differential jet ring.** For every `n` and `j` there is ONE
`P ∈ ℤ[X₀, ..., X₄]` with `iteratedDeriv n (towerU j) u = P(towerU 0 u, ..., towerU 4 u)` for
ALL `u : ℂ`. -/
theorem towerU_jet_universal (n : ℕ) (j : Fin 5) :
    ∃ P : MvPolynomial (Fin 5) ℤ, ∀ u : ℂ,
      iteratedDeriv n (towerU j) u = MvPolynomial.aeval (fun k => towerU k u) P :=
  ⟨towerJetPoly n j, fun u => congrFun (towerU_iteratedDeriv_eq n j) u⟩

/-- `deriv (towerU j) u` is the derivative polynomial evaluated at the tower. -/
theorem deriv_towerU (j : Fin 5) (u : ℂ) :
    deriv (towerU j) u = MvPolynomial.aeval (fun k => towerU k u) (towerDerivPoly j) :=
  (hasDerivAt_towerU j u).deriv

/-- **Derivative closure** (briefed name): `deriv (towerU j)` lies in the jet ring, i.e. is a
universal integer polynomial in `(towerU 0, ..., towerU 4)`. -/
theorem towerU_deriv_mem_ring (j : Fin 5) :
    ∃ P : MvPolynomial (Fin 5) ℤ, ∀ u : ℂ,
      deriv (towerU j) u = MvPolynomial.aeval (fun k => towerU k u) P :=
  ⟨towerDerivPoly j, deriv_towerU j⟩

theorem deriv_towerU_zero (u : ℂ) : deriv (towerU 0) u = 1 := by
  rw [deriv_towerU]; simp [towerDerivPoly]

theorem deriv_towerU_one (u : ℂ) : deriv (towerU 1) u = towerU 1 u := by
  rw [deriv_towerU]; simp [towerDerivPoly]

theorem deriv_towerU_two (u : ℂ) :
    deriv (towerU 2) u = (towerU 1 u + towerU 0 u * towerU 1 u) * towerU 2 u := by
  rw [deriv_towerU]; simp [towerDerivPoly]; ring

/-! ## Section 4: Two True Negatives for Growth-Blind Jet Counts -/

/-- The period point `u_k = 2 π i k` of `z = e^u`. -/
noncomputable def periodPt (k : ℤ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)

theorem exp_periodPt (k : ℤ) : Complex.exp (periodPt k) = 1 := by
  have h := Complex.exp_int_mul_two_pi_mul_I k
  rw [show periodPt k = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by unfold periodPt; ring]
  exact h

/-- The period points are pairwise distinct (infinitely many). -/
theorem periodPt_injective : Function.Injective periodPt := by
  intro a b hab
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h : (2 * (Real.pi : ℂ) * Complex.I) * (a : ℂ) = (2 * (Real.pi : ℂ) * Complex.I) * (b : ℂ) :=
    hab
  exact_mod_cast mul_left_cancel₀ hc h

theorem tetU_periodPt (n : ℕ) (k : ℤ) : tetU n (periodPt k) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tetU_succ, ih, mul_one, exp_periodPt]

/-- **Period-point collapse.** At `u_k = 2 π i k`, `z = z^z = ^3 z = ^4 z = 1` and `u = u_k`. -/
theorem towerU_at_period (k : ℤ) :
    towerU 0 (periodPt k) = periodPt k ∧ towerU 1 (periodPt k) = 1 ∧
    towerU 2 (periodPt k) = 1 ∧ towerU 3 (periodPt k) = 1 ∧ towerU 4 (periodPt k) = 1 :=
  ⟨rfl, tetU_periodPt 1 k, tetU_periodPt 2 k, tetU_periodPt 3 k, tetU_periodPt 4 k⟩

/-- The specialization `X₀ ↦ X`, `X_j ↦ 1` (`j ≥ 1`) of the jet ring into `ℤ[X]`. -/
noncomputable def periodSpec : Fin 5 → ℤ[X] := ![Polynomial.X, 1, 1, 1, 1]

/-- The period-point jet polynomial `Q_{n,j} ∈ ℤ[X]` (independent of `k`). -/
noncomputable def periodJetPoly (n : ℕ) (j : Fin 5) : ℤ[X] :=
  MvPolynomial.aeval periodSpec (towerJetPoly n j)

/-- **True negative 1 (period points).** For every `n`, `j` there is ONE `Q : ℤ[X]`,
independent of `k`, such that for ALL `k : ℤ`,
`iteratedDeriv n (towerU j) (2 π i k) = Q(2 π i k)`. -/
theorem towerU_jet_at_period (n : ℕ) (j : Fin 5) :
    ∃ Q : ℤ[X], ∀ k : ℤ,
      iteratedDeriv n (towerU j) (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) =
        Polynomial.aeval (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) Q := by
  refine ⟨periodJetPoly n j, fun k => ?_⟩
  change iteratedDeriv n (towerU j) (periodPt k) = Polynomial.aeval (periodPt k) _
  rw [towerU_iteratedDeriv_eq, periodJetPoly]
  have hc := DFunLike.congr_fun
    (MvPolynomial.comp_aeval (R := ℤ) periodSpec (Polynomial.aeval (periodPt k))) (towerJetPoly n j)
  rw [AlgHom.comp_apply] at hc
  rw [hc]
  have hv : (fun i => towerU i (periodPt k)) =
      fun i => Polynomial.aeval (periodPt k) (periodSpec i) := by
    funext i
    obtain ⟨h0, h1, h2, h3, h4⟩ := towerU_at_period k
    fin_cases i
    · simp [periodSpec, h0]
    · simp [periodSpec, h1]
    · simp [periodSpec, h2]
    · simp [periodSpec, h3]
    · simp [periodSpec, h4]
  exact congrArg (fun v => MvPolynomial.aeval v (towerJetPoly n j)) hv

/-- All jets of all five tower functions at `2 π i k` lie in the ring `ℤ[2 π i k]`. -/
theorem towerU_jet_at_period_mem_adjoin (n : ℕ) (j : Fin 5) (k : ℤ) :
    iteratedDeriv n (towerU j) (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ∈
      Algebra.adjoin ℤ {2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)} := by
  obtain ⟨Q, hQ⟩ := towerU_jet_at_period n j
  rw [hQ k]
  exact Polynomial.aeval_mem_adjoin_singleton ℤ _

/-- Concrete check (audit Section 4.3): `d/du z^z = 1 + u_k` at `u_k = 2 π i k`. -/
theorem deriv_towerU_two_at_period (k : ℤ) :
    deriv (towerU 2) (periodPt k) = 1 + periodPt k := by
  obtain ⟨h0, h1, h2, -, -⟩ := towerU_at_period k
  rw [deriv_towerU_two, h0, h1, h2]
  ring

/-- `t ↦ ^n t` is continuous on `(0, ∞)`. -/
theorem continuousOn_tetration (n : ℕ) :
    ContinuousOn (fun x => PiTower.tetration x n) (Set.Ioi 0) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
      Real.continuousOn_log.mono fun x hx => ne_of_gt hx
    refine ((ih.mul hlog).rexp).congr ?_
    intro x hx
    exact PiTower.tetration_exp_log hx n

theorem tetration_one_base (n : ℕ) : PiTower.tetration 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [PiTower.tetration_succ, Real.one_rpow]

theorem tetration_two_four : PiTower.tetration 2 4 = 65536 := by
  have h1 : PiTower.tetration 2 1 = 2 := PiTower.tetration_one 2
  have h2 : PiTower.tetration 2 2 = 4 := by
    rw [PiTower.tetration_succ, h1, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h3 : PiTower.tetration 2 3 = 16 := by
    rw [PiTower.tetration_succ, h2, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [PiTower.tetration_succ, h3, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- **Existence of the audit decoy.** There is a real super-root `t ∈ (1, 2)` with `^4 t = 10`. -/
theorem exists_superroot_ten : ∃ t : ℝ, 1 < t ∧ t < 2 ∧ PiTower.tetration t 4 = 10 := by
  have hcont : ContinuousOn (fun x => PiTower.tetration x 4) (Set.Icc 1 2) :=
    (continuousOn_tetration 4).mono fun x hx => lt_of_lt_of_le zero_lt_one hx.1
  have hmem : (10 : ℝ) ∈ Set.Icc (PiTower.tetration 1 4) (PiTower.tetration 2 4) := by
    rw [tetration_one_base, tetration_two_four]
    constructor <;> norm_num
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont hmem
  refine ⟨t, ?_, ?_, hteq⟩
  · refine lt_of_le_of_ne ht.1 ?_
    rintro rfl
    change PiTower.tetration 1 4 = 10 at hteq
    rw [tetration_one_base] at hteq
    norm_num at hteq
  · refine lt_of_le_of_ne ht.2 ?_
    rintro rfl
    change PiTower.tetration 2 4 = 10 at hteq
    rw [tetration_two_four] at hteq
    norm_num at hteq

/-- **Jets at a real point** `u = log t` (`t > 0`): the universal polynomials evaluated at
`(log t, t, t^t, ^3 t, ^4 t)`. -/
theorem towerU_jet_at_log (n : ℕ) (j : Fin 5) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv n (towerU j) (Real.log t) =
      MvPolynomial.aeval ![(Real.log t : ℂ), (t : ℂ), (PiTower.tetration t 2 : ℂ),
        (PiTower.tetration t 3 : ℂ), (PiTower.tetration t 4 : ℂ)] (towerJetPoly n j) := by
  rw [towerU_iteratedDeriv_eq]
  have hv : (fun i => towerU i (Real.log t : ℂ)) = ![(Real.log t : ℂ), (t : ℂ),
      (PiTower.tetration t 2 : ℂ), (PiTower.tetration t 3 : ℂ), (PiTower.tetration t 4 : ℂ)] := by
    funext i
    have hb := towerU_ofReal_log_eq_tetration ht
    fin_cases i
    · exact hb.1
    · exact hb.2.1
    · rw [← PiTower.tetration_two] at hb
      exact hb.2.2.1
    · exact hb.2.2.2.1
    · exact hb.2.2.2.2
  exact congrArg (fun v => MvPolynomial.aeval v (towerJetPoly n j)) hv

/-- **True negative 2 (super-root jet indistinguishability).** The SAME universal integer
polynomial `P` gives the `n`-th jet of `towerU j` at every `u`, at `u = log π` (in terms of
`(log π, π, π^π, ^3 π, ^4 π)`), and at `u = log t` for ANY real super-root `t > 0` with
`^4 t = N ∈ ℤ` (in terms of `(log t, t, t^t, ^3 t, N)`). The jet laws do not involve `e^{iz}`, so
no argument built from them alone separates `π` from a super-root, where `^4 t ∈ ℤ` is true. -/
theorem towerU_jet_superroot_indistinguishable (n : ℕ) (j : Fin 5) {t : ℝ} (ht : 0 < t)
    {N : ℤ} (hN : PiTower.tetration t 4 = (N : ℝ)) :
    ∃ P : MvPolynomial (Fin 5) ℤ,
      (∀ u : ℂ, iteratedDeriv n (towerU j) u = MvPolynomial.aeval (fun k => towerU k u) P) ∧
      iteratedDeriv n (towerU j) (Real.log t) =
        MvPolynomial.aeval ![(Real.log t : ℂ), (t : ℂ), (PiTower.tetration t 2 : ℂ),
          (PiTower.tetration t 3 : ℂ), (N : ℂ)] P ∧
      iteratedDeriv n (towerU j) (Real.log Real.pi) =
        MvPolynomial.aeval ![(Real.log Real.pi : ℂ), (Real.pi : ℂ),
          (PiTower.tetration Real.pi 2 : ℂ), (PiTower.tetration Real.pi 3 : ℂ),
          (PiTower.tetration Real.pi 4 : ℂ)] P := by
  refine ⟨towerJetPoly n j, fun u => congrFun (towerU_iteratedDeriv_eq n j) u, ?_,
    towerU_jet_at_log n j Real.pi_pos⟩
  rw [towerU_jet_at_log n j ht, hN]
  push_cast
  rfl

/-- **The concrete decoy.** For the super-root `t ∈ (1, 2)` with `^4 t = 10`, every jet of every
tower function at `u = log t` is the universal polynomial evaluated at `(log t, t, t^t, ^3 t, 10)`. -/
theorem towerU_jet_superroot_ten :
    ∃ t : ℝ, 1 < t ∧ t < 2 ∧ PiTower.tetration t 4 = 10 ∧
      ∀ (n : ℕ) (j : Fin 5), iteratedDeriv n (towerU j) (Real.log t) =
        MvPolynomial.aeval ![(Real.log t : ℂ), (t : ℂ), (PiTower.tetration t 2 : ℂ),
          (PiTower.tetration t 3 : ℂ), (10 : ℂ)] (towerJetPoly n j) := by
  obtain ⟨t, h1, h2, h4⟩ := exists_superroot_ten
  refine ⟨t, h1, h2, h4, fun n j => ?_⟩
  rw [towerU_jet_at_log n j (by linarith), h4]
  push_cast
  rfl

/-! ## Section 5: The Infinite-Order Cauchy versus Schwarz Growth Wall -/

theorem one_lt_log_pi : 1 < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have h := Real.exp_one_lt_d9
  have h3 := Real.pi_gt_three
  linarith

theorem log_pi_pos : 0 < Real.log Real.pi := lt_trans zero_lt_one one_lt_log_pi

/-- On the real axis, `towerU 2 u = exp (u e^u)` is real. -/
theorem towerU_two_ofReal (u : ℝ) :
    towerU 2 (u : ℂ) = ((Real.exp (u * Real.exp u) : ℝ) : ℂ) := by
  rw [towerU_two_apply]
  push_cast
  rfl

/-- `‖towerU 2 (log π + R)‖ = exp ((log π + R) π e^R)`. -/
theorem norm_towerU_two_shift (R : ℝ) :
    ‖towerU 2 ((Real.log Real.pi + R : ℝ) : ℂ)‖ =
      Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) := by
  rw [towerU_two_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_add, Real.exp_log Real.pi_pos]
  ring_nf

/-- **Growth lower bound** (briefed name): on the disc `|u - log π| ≤ R` the value at
`u = log π + R` already equals `exp ((log π + R) π e^R)`. -/
theorem towerU_growth_lower_bound (R : ℝ) :
    Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) ≤
      ‖towerU 2 ((Real.log Real.pi + R : ℝ) : ℂ)‖ :=
  (norm_towerU_two_shift R).ge

/-- **Maximum modulus on the disc.** For `‖u - log π‖ ≤ R`,
`‖towerU 2 u‖ ≤ exp ((log π + R) π e^R)` (attained at `u = log π + R`, `norm_towerU_two_shift`). -/
theorem norm_towerU_two_le_on_disc {R : ℝ} {u : ℂ} (hu : ‖u - (Real.log Real.pi : ℂ)‖ ≤ R) :
    ‖towerU 2 u‖ ≤ Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) := by
  set L := Real.log Real.pi with hL
  have hL0 : 0 < L := log_pi_pos
  rw [towerU_two_apply, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hnormL : ‖(L : ℂ)‖ = L := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
  have hu1 : ‖u‖ ≤ L + R := by
    calc ‖u‖ = ‖(u - (L : ℂ)) + (L : ℂ)‖ := by ring_nf
      _ ≤ ‖u - (L : ℂ)‖ + ‖(L : ℂ)‖ := norm_add_le _ _
      _ ≤ L + R := by rw [hnormL]; linarith
  have hre : u.re ≤ L + R := by
    have h1 : (u - (L : ℂ)).re ≤ ‖u - (L : ℂ)‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith
  calc (u * Complex.exp u).re ≤ ‖u * Complex.exp u‖ := Complex.re_le_norm _
    _ = ‖u‖ * Real.exp u.re := by rw [norm_mul, Complex.norm_exp]
    _ ≤ (L + R) * Real.exp (L + R) := by
      apply mul_le_mul hu1 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le
      linarith [norm_nonneg u]
    _ = (L + R) * Real.pi * Real.exp R := by
      rw [Real.exp_add, hL, Real.exp_log Real.pi_pos]
      ring

/-- `log π + R = log (π e^R)`. -/
theorem log_pi_add_eq (R : ℝ) :
    Real.log Real.pi + R = Real.log (Real.pi * Real.exp R) := by
  rw [Real.log_mul Real.pi_ne_zero (Real.exp_ne_zero R), Real.log_exp]

theorem one_lt_pi_mul_exp {R : ℝ} (hR : 0 ≤ R) : 1 < Real.pi * Real.exp R := by
  have h1 : 1 ≤ Real.exp R := Real.one_le_exp hR
  have h3 := Real.pi_gt_three
  nlinarith

/-- On the real ray `u = log π + R`, `R ≥ 0`, the higher tower levels dominate:
`‖towerU j‖ = ^j (π e^R)` increases with `j`. -/
theorem norm_tetU_shift_mono {R : ℝ} (hR : 0 ≤ R) {m n : ℕ} (hmn : m ≤ n) :
    ‖tetU m ((Real.log Real.pi + R : ℝ) : ℂ)‖ ≤ ‖tetU n ((Real.log Real.pi + R : ℝ) : ℂ)‖ := by
  have hx := one_lt_pi_mul_exp hR
  have hx0 : 0 < Real.pi * Real.exp R := lt_trans zero_lt_one hx
  rw [log_pi_add_eq, tetU_ofReal_log hx0, tetU_ofReal_log hx0, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (PiTower.tetration_pos hx0 m), abs_of_pos (PiTower.tetration_pos hx0 n)]
  exact (PiTower.tetration_strictMono_nat hx).monotone hmn

theorem norm_towerU_two_le_three_shift {R : ℝ} (hR : 0 ≤ R) :
    ‖towerU 2 ((Real.log Real.pi + R : ℝ) : ℂ)‖ ≤ ‖towerU 3 ((Real.log Real.pi + R : ℝ) : ℂ)‖ :=
  norm_tetU_shift_mono hR (by norm_num : 2 ≤ 3)

theorem norm_towerU_three_le_four_shift {R : ℝ} (hR : 0 ≤ R) :
    ‖towerU 3 ((Real.log Real.pi + R : ℝ) : ℂ)‖ ≤ ‖towerU 4 ((Real.log Real.pi + R : ℝ) : ℂ)‖ :=
  norm_tetU_shift_mono hR (by norm_num : 3 ≤ 4)

/-- **O3 / honest framing.** The finite-order function `e^u` already satisfies
`R^T ≤ T! e^R` (Taylor series of `exp`), so the "no smallness" inequality below is NOT
order-sensitive by itself. -/
theorem o3_exp_no_smallness (T : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    R ^ T ≤ (T.factorial : ℝ) * Real.exp R := by
  have h := Real.pow_div_factorial_le_exp R hR T
  have hf : (0 : ℝ) < T.factorial := by exact_mod_cast Nat.factorial_pos T
  rw [div_le_iff₀ hf] at h
  linarith

/-- **Audit Lemma 4.1 (no smallness for `z^z`).** For every `T` and `R ≥ 0`,
`R^T ≤ T! · exp ((log π + R) π e^R) = T! · max_{|u - log π| ≤ R} |z^z|`. -/
theorem towerU_no_smallness (T : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    R ^ T ≤ (T.factorial : ℝ) * Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) := by
  refine le_trans (o3_exp_no_smallness T hR) ?_
  have hf : (0 : ℝ) ≤ T.factorial := by positivity
  apply mul_le_mul_of_nonneg_left _ hf
  apply Real.exp_le_exp.mpr
  have hL := log_pi_pos
  have h1 : 1 ≤ Real.exp R := Real.one_le_exp hR
  have h3 := Real.pi_gt_three
  have hA : 0 ≤ Real.log Real.pi + R := by linarith
  calc R ≤ (Real.log Real.pi + R) * 1 * 1 := by linarith
    _ ≤ (Real.log Real.pi + R) * Real.pi * Real.exp R := by
      apply mul_le_mul _ h1 zero_le_one (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hA

/-- **Logarithmic gain cap for infinite order.** For `D > 0`, `S / D ≥ e` and every `R > 0`:
`S log R - D e^R ≤ S log log (S / D)`. The gain of a radius `R` against growth `exp (D e^R)` is
at most `S log log (S/D)`, never `c S log S`. -/
theorem log_gain_cap {S D R : ℝ} (hD : 0 < D) (hSD : Real.exp 1 ≤ S / D) (hR : 0 < R) :
    S * Real.log R - D * Real.exp R ≤ S * Real.log (Real.log (S / D)) := by
  have hSD0 : 0 < S / D := lt_of_lt_of_le (Real.exp_pos 1) hSD
  have hS : 0 < S := by
    have := mul_pos hSD0 hD
    rwa [div_mul_cancel₀ S hD.ne'] at this
  set y := Real.log (S / D) with hy
  have hy1 : 1 ≤ y := (Real.le_log_iff_exp_le hSD0).mpr hSD
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hDe : 0 ≤ D * Real.exp R := by positivity
  rcases le_or_gt R y with hRy | hRy
  · have hlog : Real.log R ≤ Real.log y := Real.log_le_log hR hRy
    nlinarith
  · -- `log R - log y = log (R/y) ≤ R/y - 1 ≤ R - y ≤ e^{R-y}`, and `D e^R = S e^{R-y}`.
    have hq : 0 < R / y := div_pos hR hy0
    have h1 : Real.log R - Real.log y ≤ R - y := by
      rw [← Real.log_div hR.ne' hy0.ne']
      have hle := Real.log_le_sub_one_of_pos hq
      have hdiv : R / y - 1 = (R - y) / y := by field_simp
      have hdiv2 : (R - y) / y ≤ R - y := div_le_self (by linarith) hy1
      linarith
    have h2 : R - y ≤ Real.exp (R - y) := by linarith [Real.add_one_le_exp (R - y)]
    have h3 : D * Real.exp R = S * Real.exp (R - y) := by
      rw [show R = y + (R - y) by ring, Real.exp_add, hy, Real.exp_log hSD0]
      field_simp
      ring_nf
    have h4 : S * (Real.log R - Real.log y) ≤ S * Real.exp (R - y) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) hS.le
    nlinarith

/-- **Schwarz-gain cap** (with the radius ratio `R / (2r)`): for `r > 0`, `D > 0`, `S / D ≥ e`
and every `R > 0`, `S log (R / (2r)) - D e^R ≤ S log log (S/D) - S log (2r)`. -/
theorem schwarz_gain_cap {S D R r : ℝ} (hD : 0 < D) (hSD : Real.exp 1 ≤ S / D) (hR : 0 < R)
    (hr : 0 < r) :
    S * Real.log (R / (2 * r)) - D * Real.exp R ≤
      S * Real.log (Real.log (S / D)) - S * Real.log (2 * r) := by
  have h := log_gain_cap hD hSD hR
  rw [Real.log_div hR.ne' (by positivity)]
  linarith

/-- For `2r ≥ 1` the Schwarz gain is capped by `S log log (S/D)` itself. -/
theorem schwarz_gain_cap_of_half_le {S D R r : ℝ} (hD : 0 < D) (hSD : Real.exp 1 ≤ S / D)
    (hR : 0 < R) (hr : 1 / 2 ≤ r) :
    S * Real.log (R / (2 * r)) - D * Real.exp R ≤ S * Real.log (Real.log (S / D)) := by
  have hr0 : 0 < r := by linarith
  have h := schwarz_gain_cap hD hSD hR hr0
  have hSD0 : 0 < S / D := lt_of_lt_of_le (Real.exp_pos 1) hSD
  have hS : 0 ≤ S := by
    have := mul_pos hSD0 hD
    rw [div_mul_cancel₀ S hD.ne'] at this
    exact this.le
  have hl : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith)
  nlinarith

/-- **O3 witness (finite order breaks the cap).** For finite-order growth `exp (D R)` the
gain `S log R - D R` at `R = S / D` equals `S (log (S/D) - 1)`, which strictly exceeds the
infinite-order cap `S log log (S/D)` whenever `S / D > e`. -/
theorem o3_finite_order_exceeds_cap {S D : ℝ} (hD : 0 < D) (hSD : Real.exp 1 < S / D) :
    S * Real.log (Real.log (S / D)) < S * Real.log (S / D) - D * (S / D) := by
  have hSD0 : 0 < S / D := lt_trans (Real.exp_pos 1) hSD
  have hS : 0 < S := by
    have := mul_pos hSD0 hD
    rwa [div_mul_cancel₀ S hD.ne'] at this
  have hy1 : 1 < Real.log (S / D) := (Real.lt_log_iff_exp_lt hSD0).mpr hSD
  have hlt := Real.log_lt_sub_one_of_pos (lt_trans zero_lt_one hy1) hy1.ne'
  have hDS : D * (S / D) = S := by field_simp
  rw [hDS]
  nlinarith

/-- **Uniform Cauchy-ratio bound against `exp (e^R)`.** For `T ≥ 3` and every `R > 0`:
`(T / (e log T))^T · R^T ≤ T! · exp (e^R)`. -/
theorem pow_le_factorial_mul_exp_exp {T : ℕ} (hT : 3 ≤ T) {R : ℝ} (hR : 0 < R) :
    ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T ≤
      (T.factorial : ℝ) * Real.exp (Real.exp R) := by
  have hT3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have he3 : Real.exp 1 ≤ (T : ℝ) / 1 := by
    rw [div_one]; linarith [Real.exp_one_lt_d9]
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  -- `T log R ≤ e^R + T log log T`
  have hcap := log_gain_cap (S := (T : ℝ)) (D := 1) one_pos he3 hR
  rw [div_one, one_mul] at hcap
  -- exponentiate: `R^T ≤ (log T)^T · exp (e^R)`
  have hRT : R ^ T ≤ Real.log T ^ T * Real.exp (Real.exp R) := by
    have e1 : R ^ T = Real.exp ((T : ℝ) * Real.log R) := by
      rw [Real.exp_nat_mul, Real.exp_log hR]
    have e2 : Real.log T ^ T = Real.exp ((T : ℝ) * Real.log (Real.log T)) := by
      rw [Real.exp_nat_mul, Real.exp_log hlogT]
    rw [e1, e2, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Stirling-free lower bound `T^T / e^T ≤ T!`
  have hfac : (T : ℝ) ^ T / Real.exp 1 ^ T ≤ T.factorial := by
    have h := Real.pow_div_factorial_le_exp (T : ℝ) hT0.le T
    have hf : (0 : ℝ) < T.factorial := by exact_mod_cast Nat.factorial_pos T
    rw [← Real.exp_nat_mul, mul_one]
    rw [div_le_iff₀ hf] at h
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hc : (0 : ℝ) < Real.log T ^ T := pow_pos hlogT T
  calc ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T
      = (T : ℝ) ^ T / Real.exp 1 ^ T / Real.log T ^ T * R ^ T := by
        rw [div_pow, mul_pow, div_div]
    _ ≤ (T : ℝ) ^ T / Real.exp 1 ^ T / Real.log T ^ T *
          (Real.log T ^ T * Real.exp (Real.exp R)) :=
        mul_le_mul_of_nonneg_left hRT (by positivity)
    _ = (T : ℝ) ^ T / Real.exp 1 ^ T * Real.exp (Real.exp R) := by
        field_simp
    _ ≤ (T.factorial : ℝ) * Real.exp (Real.exp R) :=
        mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le

/-- `exp (e^R) ≤ exp ((log π + R) π e^R)` for `R ≥ 0`. -/
theorem exp_exp_le_towerU_two_max {R : ℝ} (hR : 0 ≤ R) :
    Real.exp (Real.exp R) ≤ Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) := by
  apply Real.exp_le_exp.mpr
  have hL := one_lt_log_pi
  have h3 := Real.pi_gt_three
  have he := Real.exp_pos R
  have h1 : 1 ≤ (Real.log Real.pi + R) * Real.pi := by nlinarith
  nlinarith

/-- **The infinite-order growth wall for `z^z` (uniform in the radius).** For every `T ≥ 3` and
EVERY `R > 0`: `(T / (e log T))^T · R^T ≤ T! · max_{|u - log π| ≤ R} |z^z|`. So the Cauchy ratio
`T! M(R) / R^T` is at least `(T / (e log T))^T` at every radius. -/
theorem towerU_growth_wall {T : ℕ} (hT : 3 ≤ T) {R : ℝ} (hR : 0 < R) :
    ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T ≤
      (T.factorial : ℝ) * Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) :=
  (pow_le_factorial_mul_exp_exp hT hR).trans
    (mul_le_mul_of_nonneg_left (exp_exp_le_towerU_two_max hR.le) (by positivity))

/-- The same wall stated with the attained value `‖towerU 2 (log π + R)‖`. -/
theorem towerU_growth_wall_norm {T : ℕ} (hT : 3 ≤ T) {R : ℝ} (hR : 0 < R) :
    ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T * R ^ T ≤
      (T.factorial : ℝ) * ‖towerU 2 ((Real.log Real.pi + R : ℝ) : ℂ)‖ := by
  rw [norm_towerU_two_shift]
  exact towerU_growth_wall hT hR

/-- Eventually `c ≤ T / (e log T)`, for every constant `c`. -/
theorem eventually_le_growth_base (c : ℝ) :
    ∀ᶠ T : ℕ in atTop, c ≤ (T : ℝ) / (Real.exp 1 * Real.log T) := by
  have hlim : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using h
  have hN := (hlim.comp tendsto_natCast_atTop_atTop)
  have hc : (0 : ℝ) < 1 / (Real.exp 1 * (max c 1)) := by positivity
  have hev := hN.eventually (gt_mem_nhds hc)
  filter_upwards [hev, eventually_ge_atTop 3] with T hT hT3
  simp only [Function.comp_apply] at hT
  have hT3' : (3 : ℝ) ≤ T := by exact_mod_cast hT3
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hm : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  have he := Real.exp_pos 1
  have hlt : Real.exp 1 * (max c 1) * Real.log T < T := by
    calc Real.exp 1 * max c 1 * Real.log T
        < Real.exp 1 * max c 1 * (1 / (Real.exp 1 * max c 1) * T) :=
          mul_lt_mul_of_pos_left ((div_lt_iff₀ hT0).mp hT) (by positivity)
      _ = T := by field_simp
  have hle : max c 1 ≤ (T : ℝ) / (Real.exp 1 * Real.log T) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact (le_max_left c 1).trans hle

/-- **Divergence of the wall:** `(T / (e log T))^T → ∞`. (The bare divergence is not
order-sensitive: the `e^u` ratio `min_R T! e^R / R^T ≈ √(2 π T)` also diverges; the
discriminating content is the super-exponential rate, see `o3_wall_separates_finite_order`.) -/
theorem tendsto_growth_wall_rate :
    Tendsto (fun T : ℕ => ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [eventually_le_growth_base 2] with T hT
  exact pow_le_pow_left₀ zero_le_two hT T

/-- **No smallness, uniformly in the radius.** For every constant `C` there is `T₀` such that for
all `T ≥ T₀` and ALL `R > 0`: `C · R^T ≤ T! · exp ((log π + R) π e^R)`.
Honest framing: this statement alone is NOT order-sensitive (it also holds with `e^R` in place of
the tower maximum, since `min_R T! e^R / R^T ≈ √(2 π T) → ∞`); the order-sensitive content is
the rate in `towerU_growth_wall` and `o3_wall_separates_finite_order`. -/
theorem towerU_no_smallness_uniform (C : ℝ) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ R : ℝ, 0 < R →
      C * R ^ T ≤ (T.factorial : ℝ) * Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) := by
  have hev : ∀ᶠ T : ℕ in atTop,
      C ≤ ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T ∧ 3 ≤ T :=
    (tendsto_atTop.mp tendsto_growth_wall_rate C).and (eventually_ge_atTop 3)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  refine ⟨T₀, fun T hT R hR => ?_⟩
  obtain ⟨hC, hT3⟩ := hT₀ T hT
  exact (mul_le_mul_of_nonneg_right hC (pow_nonneg hR.le T)).trans (towerU_growth_wall hT3 hR)

/-- **O3 witness (the wall separates infinite from finite order).** Eventually in `T`, the
finite-order Cauchy ratio `T! e^R / R^T` of `e^u` at `R = T` is strictly SMALLER than the
`z^z` ratio `T! M(R) / R^T` at EVERY radius `R > 0`. -/
theorem o3_wall_separates_finite_order :
    ∀ᶠ T : ℕ in atTop, ∀ R : ℝ, 0 < R →
      (T.factorial : ℝ) * Real.exp T / (T : ℝ) ^ T <
        (T.factorial : ℝ) * Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) / R ^ T := by
  filter_upwards [eventually_le_growth_base 3, eventually_ge_atTop 3] with T hT hT3 R hR
  have hT3' : (3 : ℝ) ≤ T := by exact_mod_cast hT3
  have hT0 : (0 : ℝ) < T := by linarith
  have hRT : 0 < R ^ T := pow_pos hR T
  have hTT : (0 : ℝ) < (T : ℝ) ^ T := pow_pos hT0 T
  have hfacle : (T.factorial : ℝ) ≤ (T : ℝ) ^ T := by exact_mod_cast Nat.factorial_le_pow T
  -- finite-order ratio `≤ e^T`
  have h1 : (T.factorial : ℝ) * Real.exp T / (T : ℝ) ^ T ≤ Real.exp T := by
    rw [div_le_iff₀ hTT]
    nlinarith [Real.exp_pos (T : ℝ)]
  -- `e^T < 3^T ≤ (T/(e log T))^T`
  have hT1 : 1 ≤ T := by omega
  have h2 : Real.exp T < 3 ^ T := by
    rw [← Real.exp_one_pow]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le
      (by omega)
  have h3 : (3 : ℝ) ^ T ≤ ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T :=
    pow_le_pow_left₀ (by norm_num) hT T
  have h4 := towerU_growth_wall hT3 hR
  have h5 : ((T : ℝ) / (Real.exp 1 * Real.log T)) ^ T ≤
      (T.factorial : ℝ) * Real.exp ((Real.log Real.pi + R) * Real.pi * Real.exp R) / R ^ T := by
    rw [le_div_iff₀ hRT]
    exact h4
  linarith

end PiTower.IteratedExpGrowthWall
