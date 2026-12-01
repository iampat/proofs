/-
Copyright (c) 2026 PiTower Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.FinCases
import PiTower.Verified.Defs
import PiTower.Verified.FunctionalTowerAndModularDenom

/-!
# Round 8 Wave 8 (`w8_a1_minimal_alg_ode_order`): Exact Minimal Nonlinear Algebraic ODE Order `h` of `towerGen h`

Track A (`tet4_pi`), complementing `W7-A1` (`w7_a1_all_height_non_holonomic.lean`, which proved
linear ODE order `= ∞` for every `h ≥ 2`) by proving unconditionally in Lean 4 (zero `sorry`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) that the exact minimal
**nonlinear algebraic ODE order** of `towerGen h` is `h`:

1. **Definitions (`Section 1`):**
   - `towerGen : ℕ → ℝ → ℝ` with `towerGen 0 s = 1`, `towerGen (h + 1) s = exp (s * towerGen h s)`,
     logarithmic-derivative chain `L`, and tetration bridge `towerGen_log_eq_tetration`.
   - `odeJet r f` (`![s, f, f', ..., f^{(r)}]`) and `SatisfiesAlgOde r f`, together with
     `satisfiesAlgOde_iff_not_algIndep` and order monotonicity `satisfiesAlgOde_mono`.

2. **Part 1 — All-Height Upper Bound & Explicit Nonlinear Polynomial ODEs (`Section 2`):**
   - Formal multivariate polynomial derivation `towerDerivation h` representing `d/ds` on
     `ℝ[s, f_1, ..., f_h]`, proving `iteratedDeriv k (towerGen h) s = eval (sScale · s) (jetPoly h k)`.
   - `satisfiesAlgOde_towerGen_all_heights`: for EVERY `h : ℕ`, `SatisfiesAlgOde h (towerGen h)`
     via `MvPolynomial` transcendence degree (`h + 2 > h + 1`), using zero fraction fields.
   - Explicit polynomial ODEs for `h = 1` (`f_1' - f_1 = 0`), `h = 2`
     (`(s + 1) * (f_2 * f_2'' - (f_2')^2) - (s + 2) * f_2 * f_2' = 0`), and `h = 3`
     quadratic second-jet identity in `f_1` (`towerGen_three_second_jet_quadratic_in_f1`).

3. **Functional Algebraic Independence & Char-0 Jacobian Criterion (`Section 3`):**
   - `algIndep_sScale`: `(s, f_1, ..., f_h)` are algebraically independent over `ℝ`, deduced from
     `PiTower.FunctionalTowerAndModularDenom.algIndep_realTowerAsc_Ioi`.
   - `algIndep_mvPoly_of_jacobian_det_ne_zero` and `algIndep_mvPoly_of_jacobian_det_eval_ne_zero`:
     nonzero Jacobian determinant at a single real point implies algebraic independence of
     `n` polynomials in `MvPolynomial (Fin n) ℝ`.

4. **Part 2 — Exact Lower Bounds & Minimal Order `h` for `h = 1, 2, 3, 4` (`Section 4`):**
   - Point evaluations of the Jacobian matrices of `(s, f_h, ..., f_h^{(h-1)})` at
     `s = 0, f_1 = ⋯ = f_h = 1` give determinants `1, -1, -2, 12 ≠ 0` for `h = 1, 2, 3, 4`.
   - `not_satisfiesAlgOde_pred_one_to_four` and `minimal_alg_ode_order_one_to_four`:
     for every `h ∈ {1, 2, 3, 4}`, `SatisfiesAlgOde h (towerGen h) ∧ ∀ r < h, ¬ SatisfiesAlgOde r (towerGen h)`.

5. **Part 3 — O3 Controls & Linear vs. Nonlinear Contrast (`Section 5`):**
   - `satisfiesAlgOde_towerGen_zero`: `towerGen 0 = 1` satisfies the order-0 algebraic ODE
     `y - 1 = 0`, contrasting sharply with `¬ SatisfiesAlgOde 0 (towerGen h)` for `h ∈ {1, 2, 3, 4}`
     and with the infinite linear ODE order of `towerGen h` for `h ∈ {2, 3, 4}`.
-/

namespace PiTower.Staging.W8A1MinimalAlgOdeOrder

open MvPolynomial Matrix
open scoped Cardinal

/-! ## Section 1: Tower Generators, Derivative Chain & Algebraic ODE Predicate -/

/-- Recursive height-`h` tetration generating function `towerGen h s`, satisfying
`towerGen 0 s = 1` and `towerGen (h + 1) s = exp (s * towerGen h s)`. -/
noncomputable def towerGen : ℕ → ℝ → ℝ
  | 0, _ => 1
  | h + 1, s => Real.exp (s * towerGen h s)

@[simp]
theorem towerGen_zero (s : ℝ) : towerGen 0 s = 1 := rfl

@[simp]
theorem towerGen_succ (h : ℕ) (s : ℝ) : towerGen (h + 1) s = Real.exp (s * towerGen h s) := rfl

theorem towerGen_one_eq_exp : towerGen 1 = Real.exp := by
  funext s
  simp [towerGen]

theorem towerGen_pos : ∀ (h : ℕ) (s : ℝ), 0 < towerGen h s
  | 0, _ => zero_lt_one
  | _ + 1, _ => Real.exp_pos _

theorem towerGen_ne_zero (h : ℕ) (s : ℝ) : towerGen h s ≠ 0 :=
  (towerGen_pos h s).ne'

/-- Exact bridge to `PiTower.tetration`: for every height `h : ℕ` and base `b > 0`,
`towerGen h (Real.log b) = PiTower.tetration b h`. -/
theorem towerGen_log_eq_tetration : ∀ (h : ℕ) {b : ℝ}, 0 < b →
    towerGen h (Real.log b) = PiTower.tetration b h
  | 0, _, _ => by simp
  | h + 1, b, hb => by
    rw [towerGen_succ, towerGen_log_eq_tetration h hb, mul_comm, PiTower.tetration_exp_log hb h]

/-- Specialization to base `π` at arbitrary height `h : ℕ`. -/
theorem towerGen_log_pi_eq_tetration (h : ℕ) :
    towerGen h (Real.log Real.pi) = PiTower.tetration Real.pi h :=
  towerGen_log_eq_tetration h Real.pi_pos

/-- Inductive logarithmic-derivative multiplier chain `L k : ℝ → ℝ`:
`L 0 s = 1` and `L (k + 1) s = 1 + s * L k s * towerGen k s`. -/
noncomputable def L : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, s => 1 + s * L k s * towerGen k s

@[simp]
theorem L_zero (s : ℝ) : L 0 s = 1 := rfl

@[simp]
theorem L_succ (k : ℕ) (s : ℝ) : L (k + 1) s = 1 + s * L k s * towerGen k s := rfl

/-- Exact derivative of `w ↦ w * towerGen k w` for all `k : ℕ`. -/
theorem hasDerivAt_mul_towerGen : ∀ (k : ℕ) (s : ℝ),
    HasDerivAt (fun w : ℝ => w * towerGen k w) (L k s * towerGen k s) s
  | 0, s => by
    convert hasDerivAt_id s using 1
    · funext w; simp [towerGen]
    · simp [L, towerGen]
  | k + 1, s => by
    have hprev := hasDerivAt_mul_towerGen k s
    have hgen : HasDerivAt (towerGen (k + 1)) (L k s * towerGen k s * towerGen (k + 1) s) s := by
      convert hprev.exp using 1
      · funext w; rw [towerGen_succ]
      · rw [towerGen_succ]; ring
    have hmul : HasDerivAt (fun w : ℝ => w * towerGen (k + 1) w)
        (1 * towerGen (k + 1) s + s * (L k s * towerGen k s * towerGen (k + 1) s)) s :=
      (hasDerivAt_id s).mul hgen
    convert hmul using 1
    rw [L_succ]; ring

/-- Exact derivative of `towerGen (k + 1)`:
`(towerGen (k + 1))'(s) = L k s * towerGen k s * towerGen (k + 1) s`. -/
theorem hasDerivAt_towerGen_succ (k : ℕ) (s : ℝ) :
    HasDerivAt (towerGen (k + 1)) (L k s * towerGen k s * towerGen (k + 1) s) s := by
  convert (hasDerivAt_mul_towerGen k s).exp using 1
  · funext w; rw [towerGen_succ]
  · rw [towerGen_succ]; ring

/-- The order-`r` jet tuple `![s, f, f', ..., f^{(r)}]` in `Fin (r + 2) → ℝ → ℝ`. -/
noncomputable def odeJet (r : ℕ) (f : ℝ → ℝ) : Fin (r + 2) → ℝ → ℝ :=
  fun i s => if (i : ℕ) = 0 then s else iteratedDeriv ((i : ℕ) - 1) f s

/-- `f : ℝ → ℝ` satisfies a nontrivial algebraic ODE of order `r` over `ℝ` if there exists a
nonzero multivariate polynomial `P ∈ ℝ[s, y_0, ..., y_r]` vanishing identically on
`(s, f(s), f'(s), ..., f^{(r)}(s))`. -/
def SatisfiesAlgOde (r : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin (r + 2)) ℝ, P ≠ 0 ∧
    ∀ s : ℝ, MvPolynomial.eval
      (fun i : Fin (r + 2) => if (i : ℕ) = 0 then s else iteratedDeriv ((i : ℕ) - 1) f s) P = 0

theorem odeJet_eq_cons (r : ℕ) (f : ℝ → ℝ) (s : ℝ) :
    (fun i : Fin (r + 2) => if (i : ℕ) = 0 then s else iteratedDeriv ((i : ℕ) - 1) f s) =
      Fin.cons s (fun j : Fin (r + 1) => iteratedDeriv (j : ℕ) f s) := by
  ext i
  refine Fin.cases rfl (fun j => ?_) i
  simp

/-- Pointwise evaluation of `MvPolynomial.aeval` in any function algebra `X → R`. -/
theorem aeval_fun_apply_ring {ι X R : Type*} [CommRing R] (f : ι → X → R)
    (P : MvPolynomial ι R) (x : X) :
    (MvPolynomial.aeval f P) x = MvPolynomial.eval (fun i => f i x) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    rfl
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, hp]

/-- Commutation of `MvPolynomial.eval` with `algebraMap ℝ ℂ`. -/
theorem eval_map_ofReal {ι : Type*} (f : ι → ℝ) (P : MvPolynomial ι ℝ) :
    MvPolynomial.eval (fun i => (f i : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) P) =
      ((MvPolynomial.eval f P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Equivalence between satisfying an order-`r` algebraic ODE and algebraic dependence of the
order-`r` jet tuple `![s, f, f', ..., f^{(r)}]` over `ℝ`. -/
theorem satisfiesAlgOde_iff_not_algIndep (r : ℕ) (f : ℝ → ℝ) :
    SatisfiesAlgOde r f ↔ ¬ AlgebraicIndependent ℝ (odeJet r f) := by
  rw [algebraicIndependent_iff]
  push Not
  constructor
  · rintro ⟨P, hP0, hPeval⟩
    refine ⟨P, ?_, hP0⟩
    ext s
    rw [aeval_fun_apply_ring, Pi.zero_apply]
    exact hPeval s
  · rintro ⟨P, hPaeval, hP0⟩
    refine ⟨P, hP0, fun s => ?_⟩
    have hs := congrFun hPaeval s
    rw [aeval_fun_apply_ring, Pi.zero_apply] at hs
    exact hs

/-- Monotonicity of `SatisfiesAlgOde` in the differential order `r`. -/
theorem satisfiesAlgOde_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {f : ℝ → ℝ}
    (h : SatisfiesAlgOde r₁ f) : SatisfiesAlgOde r₂ f := by
  rw [satisfiesAlgOde_iff_not_algIndep] at h ⊢
  intro hind
  apply h
  have hcomp := hind.comp (Fin.castLE (Nat.add_le_add_right hr 2))
    (Fin.castLE_injective (Nat.add_le_add_right hr 2))
  have heq : odeJet r₂ f ∘ Fin.castLE (Nat.add_le_add_right hr 2) = odeJet r₁ f := by
    ext i s
    simp [odeJet]
  rwa [heq] at hcomp

/-! ## Section 2: Formal Jet Derivation & Part 1 Upper Bounds -/

/-- The `s`-chart real scale hierarchy: `sScale 0 = id`, `sScale (k + 1) = towerGen (k + 1)`. -/
noncomputable def sScale : ℕ → ℝ → ℝ
  | 0 => id
  | k + 1 => towerGen (k + 1)

@[simp]
theorem sScale_zero (s : ℝ) : sScale 0 s = s := rfl

@[simp]
theorem sScale_succ (k : ℕ) (s : ℝ) : sScale (k + 1) s = towerGen (k + 1) s := rfl

/-- Polynomial representative of `towerGen k` inside `MvPolynomial (Fin (h + 1)) ℝ` (`k ≤ h`). -/
noncomputable def varTower (h k : ℕ) : MvPolynomial (Fin (h + 1)) ℝ :=
  if k = 0 then 1
  else if hlt : k < h + 1 then X ⟨k, hlt⟩
  else 0

/-- Polynomial representative of `L k` inside `MvPolynomial (Fin (h + 1)) ℝ`. -/
noncomputable def LPoly (h : ℕ) : ℕ → MvPolynomial (Fin (h + 1)) ℝ
  | 0 => 1
  | k + 1 => 1 + X 0 * (LPoly h k * varTower h k)

/-- Formal derivative of coordinate `X i` inside `MvPolynomial (Fin (h + 1)) ℝ`. -/
noncomputable def varDeriv (h : ℕ) (i : Fin (h + 1)) : MvPolynomial (Fin (h + 1)) ℝ :=
  match i.1 with
  | 0 => 1
  | m + 1 => LPoly h m * varTower h m * X i

/-- The formal derivation `d/ds` on `MvPolynomial (Fin (h + 1)) ℝ` representing differentiation
along `(s, towerGen 1 s, ..., towerGen h s)`. -/
noncomputable def towerDerivation (h : ℕ) :
    Derivation ℝ (MvPolynomial (Fin (h + 1)) ℝ) (MvPolynomial (Fin (h + 1)) ℝ) :=
  mkDerivation ℝ (varDeriv h)

@[simp]
theorem towerDerivation_X (h : ℕ) (i : Fin (h + 1)) :
    towerDerivation h (X i) = varDeriv h i :=
  mkDerivation_X ℝ (varDeriv h) i

@[simp]
theorem towerDerivation_one (h : ℕ) :
    towerDerivation h 1 = 0 :=
  (towerDerivation h).map_one_eq_zero

@[simp]
theorem towerDerivation_mul (h : ℕ) (p q : MvPolynomial (Fin (h + 1)) ℝ) :
    towerDerivation h (p * q) = towerDerivation h p * q + p * towerDerivation h q := by
  rw [(towerDerivation h).leibniz p q, smul_eq_mul, smul_eq_mul]
  ring

/-- Polynomial representative of `iteratedDeriv k (towerGen h)` in `MvPolynomial (Fin (h + 1)) ℝ`. -/
noncomputable def jetPoly (h : ℕ) : ℕ → MvPolynomial (Fin (h + 1)) ℝ
  | 0 => varTower h h
  | k + 1 => towerDerivation h (jetPoly h k)

theorem eval_sScale_varTower (h : ℕ) {k : ℕ} (hk : k ≤ h) (s : ℝ) :
    eval (fun i : Fin (h + 1) => sScale i.1 s) (varTower h k) = towerGen k s := by
  cases k with
  | zero => simp [varTower]
  | succ m =>
    have hlt : m + 1 < h + 1 := Nat.succ_lt_succ hk
    simp [varTower, hlt]

theorem eval_sScale_LPoly (h : ℕ) : ∀ {k : ℕ}, k ≤ h → ∀ s : ℝ,
    eval (fun i : Fin (h + 1) => sScale i.1 s) (LPoly h k) = L k s
  | 0, _, _ => by simp [LPoly]
  | k + 1, hk, s => by
    have hk' : k ≤ h := Nat.le_of_succ_le hk
    simp only [LPoly, map_add, map_one, map_mul, eval_X, Fin.val_zero, sScale_zero,
      eval_sScale_LPoly h hk' s, eval_sScale_varTower h hk' s, L_succ]
    ring

theorem hasDerivAt_sScale (h : ℕ) (i : Fin (h + 1)) (s : ℝ) :
    HasDerivAt (fun w : ℝ => sScale i.1 w)
      (eval (fun j : Fin (h + 1) => sScale j.1 s) (varDeriv h i)) s := by
  rcases i with ⟨val, hlt⟩
  cases val with
  | zero =>
    dsimp only [varDeriv, sScale_zero]
    rw [map_one]
    exact hasDerivAt_id s
  | succ m =>
    have hm : m ≤ h := by omega
    dsimp only [varDeriv, sScale_succ]
    simp only [map_mul, eval_sScale_LPoly h hm s, eval_sScale_varTower h hm s, eval_X, sScale_succ]
    exact hasDerivAt_towerGen_succ m s

theorem hasDerivAt_eval_sScale (h : ℕ) (P : MvPolynomial (Fin (h + 1)) ℝ) (s : ℝ) :
    HasDerivAt (fun w : ℝ => eval (fun i : Fin (h + 1) => sScale i.1 w) P)
      (eval (fun i : Fin (h + 1) => sScale i.1 s) (towerDerivation h P)) s := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, towerDerivation, derivation_C, map_zero]
    exact hasDerivAt_const s a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hmul := hp.mul (hasDerivAt_sScale h i s)
    convert hmul using 1
    · funext w; simp
    · simp only [towerDerivation, Derivation.leibniz, mkDerivation_X, smul_eq_mul,
        map_add, map_mul, eval_X]
      ring

/-- Every `k`-th derivative of `towerGen h` is the exact evaluation of `jetPoly h k` at
`(s, towerGen 1 s, ..., towerGen h s)`. -/
theorem iteratedDeriv_towerGen_eq_eval_jetPoly (h : ℕ) : ∀ (k : ℕ) (s : ℝ),
    iteratedDeriv k (towerGen h) s =
      eval (fun i : Fin (h + 1) => sScale i.1 s) (jetPoly h k)
  | 0, s => by
    rw [iteratedDeriv_zero]
    exact (eval_sScale_varTower h le_rfl s).symm
  | k + 1, s => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (towerGen h) =
        fun w : ℝ => eval (fun i : Fin (h + 1) => sScale i.1 w) (jetPoly h k) :=
      funext (iteratedDeriv_towerGen_eq_eval_jetPoly h k)
    rw [hfun, (hasDerivAt_eval_sScale h (jetPoly h k) s).deriv]
    rfl

/-- The `(h + 2)`-tuple of polynomials in `MvPolynomial (Fin (h + 1)) ℝ` representing the
order-`h` jet `(s, towerGen h, ..., (towerGen h)^{(h)})`. -/
noncomputable def odeJetPoly (h : ℕ) : Fin (h + 2) → MvPolynomial (Fin (h + 1)) ℝ :=
  fun j => if (j : ℕ) = 0 then X 0 else jetPoly h ((j : ℕ) - 1)

theorem odeJet_towerGen_eq_eval_odeJetPoly (h : ℕ) (j : Fin (h + 2)) (s : ℝ) :
    odeJet h (towerGen h) j s =
      eval (fun i : Fin (h + 1) => sScale i.1 s) (odeJetPoly h j) := by
  dsimp only [odeJet, odeJetPoly]
  split_ifs with hj
  · simp [sScale_zero]
  · exact iteratedDeriv_towerGen_eq_eval_jetPoly h ((j : ℕ) - 1) s

/-- Any `n + 1` elements of `MvPolynomial (Fin n) ℝ` are algebraically dependent over `ℝ`. -/
theorem not_algIndep_mvPoly_succ {n : ℕ} (Q : Fin (n + 1) → MvPolynomial (Fin n) ℝ) :
    ¬ AlgebraicIndependent ℝ Q := by
  intro hQ
  have hle := hQ.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at hle
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_id, Nat.cast_le] at hle
  omega

/-- Composition law for evaluating an `aeval`-image in `MvPolynomial`. -/
theorem eval_aeval_mvPoly {σ τ R : Type*} [CommRing R] (x : σ → R)
    (Q : τ → MvPolynomial σ R) (P : MvPolynomial τ R) :
    eval x (aeval Q P) = eval (fun j => eval x (Q j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    change eval x (aeval Q (p + q)) = eval (fun j => eval x (Q j)) (p + q)
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    change eval x (aeval Q (p * X j)) = eval (fun j => eval x (Q j)) (p * X j)
    rw [map_mul, map_mul, map_mul, aeval_X, eval_X, hp]

/-- **Part 1 — General All-Height Upper Bound (`satisfiesAlgOde_towerGen_all_heights`):**
For EVERY height `h : ℕ`, `towerGen h` satisfies a nontrivial algebraic ODE of order `h` over `ℝ`. -/
theorem satisfiesAlgOde_towerGen_all_heights (h : ℕ) :
    SatisfiesAlgOde h (towerGen h) := by
  have hdep := not_algIndep_mvPoly_succ (odeJetPoly h)
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨P, hPaeval, hP0⟩
  refine ⟨P, hP0, fun s => ?_⟩
  have hev := congrArg (eval (fun i : Fin (h + 1) => sScale i.1 s)) hPaeval
  rw [eval_aeval_mvPoly, map_zero] at hev
  have hfun : (fun j : Fin (h + 2) =>
        eval (fun i : Fin (h + 1) => sScale i.1 s) (odeJetPoly h j)) =
      (fun j : Fin (h + 2) => odeJet h (towerGen h) j s) := by
    ext j
    exact (odeJet_towerGen_eq_eval_odeJetPoly h j s).symm
  rwa [hfun] at hev

/-- Corollary for `h ≥ 1`: every `towerGen h` (`h ≥ 1`) satisfies an algebraic ODE of order `h`. -/
theorem satisfiesAlgOde_towerGen_of_ge_one {h : ℕ} (_hh : 1 ≤ h) :
    SatisfiesAlgOde h (towerGen h) :=
  satisfiesAlgOde_towerGen_all_heights h

/-- Explicit polynomial witness for `h = 1`: `y_1 - y_0` (`f_1' - f_1 = 0`). -/
noncomputable def polyOdeOne : MvPolynomial (Fin 3) ℝ :=
  X 2 - X 1

theorem polyOdeOne_ne_zero : polyOdeOne ≠ 0 := by
  intro h0
  have h1 : eval ![0, 0, 1] polyOdeOne = 0 := by rw [h0, map_zero]
  norm_num [polyOdeOne] at h1

theorem towerGen_one_explicit_alg_ode (s : ℝ) :
    iteratedDeriv 1 (towerGen 1) s - towerGen 1 s = 0 := by
  rw [iteratedDeriv_one, towerGen_one_eq_exp, Real.deriv_exp, sub_self]

theorem satisfiesAlgOde_towerGen_one_explicit : SatisfiesAlgOde 1 (towerGen 1) := by
  refine ⟨polyOdeOne, polyOdeOne_ne_zero, fun s => ?_⟩
  rw [odeJet_eq_cons]
  simp only [polyOdeOne, map_sub, eval_X]
  change iteratedDeriv 1 (towerGen 1) s - iteratedDeriv 0 (towerGen 1) s = 0
  rw [iteratedDeriv_zero]
  exact towerGen_one_explicit_alg_ode s

/-- Explicit polynomial witness for `h = 2`:
`(s + 1) * (y * y'' - (y')^2) - (s + 2) * y * y'`. -/
noncomputable def polyOdeTwo : MvPolynomial (Fin 4) ℝ :=
  (X 0 + 1) * (X 1 * X 3 - X 2 ^ 2) - (X 0 + 2) * X 1 * X 2

theorem polyOdeTwo_ne_zero : polyOdeTwo ≠ 0 := by
  intro h0
  have h1 : eval ![0, 1, 0, 1] polyOdeTwo = 0 := by rw [h0, map_zero]
  norm_num [polyOdeTwo] at h1

/-- Direct verification of the explicit order-2 algebraic ODE for `towerGen 2`:
`(s + 1) * (f_2 * f_2'' - (f_2')^2) - (s + 2) * f_2 * f_2' = 0`. -/
theorem towerGen_two_explicit_alg_ode (s : ℝ) :
    (s + 1) * (towerGen 2 s * iteratedDeriv 2 (towerGen 2) s -
        (iteratedDeriv 1 (towerGen 2) s) ^ 2) -
      (s + 2) * towerGen 2 s * iteratedDeriv 1 (towerGen 2) s = 0 := by
  rw [iteratedDeriv_towerGen_eq_eval_jetPoly 2 1 s,
    iteratedDeriv_towerGen_eq_eval_jetPoly 2 2 s]
  simp [jetPoly, varDeriv, LPoly, varTower]
  ring

theorem satisfiesAlgOde_towerGen_two_explicit : SatisfiesAlgOde 2 (towerGen 2) := by
  refine ⟨polyOdeTwo, polyOdeTwo_ne_zero, fun s => ?_⟩
  rw [odeJet_eq_cons]
  simp only [polyOdeTwo, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, eval_X]
  change (s + 1) * (iteratedDeriv 0 (towerGen 2) s * iteratedDeriv 2 (towerGen 2) s -
        (iteratedDeriv 1 (towerGen 2) s) ^ 2) -
      (s + 2) * iteratedDeriv 0 (towerGen 2) s * iteratedDeriv 1 (towerGen 2) s = 0
  rw [iteratedDeriv_zero]
  exact towerGen_two_explicit_alg_ode s

/-- Explicit `h = 3` quadratic identity in `f_1` relating `(s, f_1, f_3, f_3', f_3'')`:
since `f_3'' * f_3 - (f_3')^2 = (L_2'/L_2 + L_1 * f_1) * f_3 * f_3'`, clearing `L_2 = 1 + s(s+1)f_1`
yields a degree-2 identity in `f_1` over `ℝ[s, f_3, f_3', f_3'']`. -/
theorem towerGen_three_second_jet_quadratic_in_f1 (s : ℝ) :
    (1 + s * (s + 1) * towerGen 1 s) *
        (towerGen 3 s * iteratedDeriv 2 (towerGen 3) s -
          (iteratedDeriv 1 (towerGen 3) s) ^ 2) =
      towerGen 1 s * (s ^ 2 + 4 * s + 2 + s * (s + 1) ^ 2 * towerGen 1 s) *
        towerGen 3 s * iteratedDeriv 1 (towerGen 3) s := by
  rw [iteratedDeriv_towerGen_eq_eval_jetPoly 3 1 s,
    iteratedDeriv_towerGen_eq_eval_jetPoly 3 2 s]
  simp [jetPoly, varDeriv, LPoly, varTower]
  ring

theorem satisfiesAlgOde_towerGen_three : SatisfiesAlgOde 3 (towerGen 3) :=
  satisfiesAlgOde_towerGen_all_heights 3

theorem satisfiesAlgOde_towerGen_four : SatisfiesAlgOde 4 (towerGen 4) :=
  satisfiesAlgOde_towerGen_all_heights 4

/-! ## Section 3: Algebraic Independence of `(s, f_1, ..., f_h)` & Char-0 Jacobian Criterion -/

theorem sScale_log_eq_realTowerScale (m : ℕ) {x : ℝ} (hx : 0 < x) :
    sScale m (Real.log x) = PiTower.FunctionalTowerAndModularDenom.realTowerScale m x := by
  cases m with
  | zero => rfl
  | succ k => exact towerGen_log_eq_tetration (k + 1) hx

/-- Unconditional functional algebraic independence of `(s, towerGen 1, ..., towerGen h)` over `ℝ`
for every `h : ℕ`. -/
theorem algIndep_sScale (h : ℕ) :
    AlgebraicIndependent ℝ (fun i : Fin (h + 1) => sScale i.1) := by
  have hC : AlgebraicIndependent ℂ
      (fun (i : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) =>
        (PiTower.FunctionalTowerAndModularDenom.realTowerScale i.1 x.1 : ℂ)) := by
    have hcomp :=
      (PiTower.FunctionalTowerAndModularDenom.algIndep_realTowerAsc_Ioi (h + 1)).comp
        Fin.succ (Fin.succ_injective (h + 1))
    simpa [Function.comp_def] using hcomp
  rw [algebraicIndependent_iff]
  intro P hP
  let PC : MvPolynomial (Fin (h + 1)) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) P
  have hPC : MvPolynomial.aeval
      (fun (i : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) =>
        (PiTower.FunctionalTowerAndModularDenom.realTowerScale i.1 x.1 : ℂ)) PC = 0 := by
    ext x
    have hx_pos : 0 < x.1 := lt_trans zero_lt_one x.2
    have hlog := congrFun hP (Real.log x.1)
    rw [aeval_fun_apply_ring, Pi.zero_apply] at hlog
    rw [aeval_fun_apply_ring, Pi.zero_apply]
    have hfun : (fun i : Fin (h + 1) =>
          (PiTower.FunctionalTowerAndModularDenom.realTowerScale i.1 x.1 : ℂ)) =
        (fun i : Fin (h + 1) => (sScale i.1 (Real.log x.1) : ℂ)) := by
      ext i
      rw [sScale_log_eq_realTowerScale i.1 hx_pos]
    rw [hfun]
    dsimp only [PC]
    rw [eval_map_ofReal, hlog, Complex.ofReal_zero]
  have hPC0 : PC = 0 := (algebraicIndependent_iff.mp hC) PC hPC
  exact MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    (by simpa [PC] using hPC0)

theorem totalDegree_pderiv_lt {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : 0 < p.totalDegree)
    (i : Fin n) : (pderiv i p).totalDegree < p.totalDegree := by
  rw [totalDegree, Finset.sup_lt_iff hp]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hm' : m + Finsupp.single i 1 ∈ p.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hle := le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hle
  omega

theorem eq_C_of_forall_pderiv_eq_zero {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (h : ∀ i : Fin n, pderiv i p = 0) : p = C (p.coeff 0) := by
  ext d
  rw [coeff_C]
  split_ifs with hd
  · subst hd; rfl
  · have hne : ∃ i : Fin n, d i ≠ 0 := by
      contrapose! hd
      ext i
      exact (hd i).symm
    rcases hne with ⟨i, hi⟩
    let d' : Fin n →₀ ℕ := d - Finsupp.single i 1
    have hsub : d' + Finsupp.single i 1 = d :=
      Finsupp.sub_add_single_one_cancel hi
    have hp0 : (pderiv i p).coeff d' = 0 := by
      simp [h i]
    rw [coeff_pderiv, hsub] at hp0
    have hcast : ((d' i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hp0).resolve_right hcast

theorem pderiv_aeval {n : ℕ} (J : Fin n → MvPolynomial (Fin n) ℝ)
    (P : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    pderiv j (aeval J P) = ∑ i : Fin n, pderiv j (J i) * aeval J (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    change pderiv j (aeval J (p + q)) = _
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, mul_add]
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, map_add, pderiv_X, Pi.single_apply,
      mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro i _ hik
        simp [Ne.symm hik]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim

/-- Jacobian matrix `(∂J_i / ∂X_j)_{j, i}` of `n` polynomials in `MvPolynomial (Fin n) ℝ`. -/
noncomputable def jacMatrix {n : ℕ} (J : Fin n → MvPolynomial (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
  Matrix.of fun j i => pderiv j (J i)

/-- **Characteristic-0 Multivariate Jacobian Criterion:**
If the Jacobian determinant of `J : Fin n → MvPolynomial (Fin n) ℝ` is nonzero, then the `n`
polynomials `J` are algebraically independent over `ℝ`. -/
theorem algIndep_mvPoly_of_jacobian_det_ne_zero {n : ℕ} (J : Fin n → MvPolynomial (Fin n) ℝ)
    (hdet : (jacMatrix J).det ≠ 0) : AlgebraicIndependent ℝ J := by
  rw [algebraicIndependent_iff]
  suffices h : ∀ d : ℕ, ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ d → aeval J P = 0 → P = 0 by
    intro P hP
    exact h P.totalDegree P le_rfl hP
  intro d
  induction d with
  | zero =>
    intro P hdeg hP
    have h0 : P.totalDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hPC : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp h0
    rw [hPC] at hP ⊢
    simpa using hP
  | succ d ih =>
    intro P hdeg hP
    by_cases h0 : P.totalDegree = 0
    · have hPC : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hPC] at hP ⊢
      simpa using hP
    · have hpos : 0 < P.totalDegree := Nat.pos_of_ne_zero h0
      have hvec : (jacMatrix J) *ᵥ (fun i => aeval J (pderiv i P)) = 0 := by
        ext j
        have hj : ((jacMatrix J) *ᵥ (fun i => aeval J (pderiv i P))) j =
            ∑ i : Fin n, pderiv j (J i) * aeval J (pderiv i P) := rfl
        rw [hj, ← pderiv_aeval, hP, map_zero, Pi.zero_apply]
      have hpderiv_zero : ∀ i : Fin n, pderiv i P = 0 := by
        intro i
        have hmul : (jacMatrix J).det * aeval J (pderiv i P) = 0 := by
          have h1 := congrFun (congrArg (fun w => (jacMatrix J).adjugate *ᵥ w) hvec) i
          simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec] using h1
        have haeval_i : aeval J (pderiv i P) = 0 := (mul_eq_zero.mp hmul).resolve_left hdet
        have hlt : (pderiv i P).totalDegree ≤ d :=
          Nat.le_of_lt_succ (lt_of_lt_of_le (totalDegree_pderiv_lt hpos i) hdeg)
        exact ih (pderiv i P) hlt haeval_i
      have hPC : P = C (P.coeff 0) := eq_C_of_forall_pderiv_eq_zero hpderiv_zero
      rw [hPC] at hP ⊢
      simpa using hP

/-- Point-evaluation Jacobian criterion: nonzero determinant of the scalar matrix at a single point
`x₀ : Fin n → ℝ` implies algebraic independence of `J : Fin n → MvPolynomial (Fin n) ℝ` over `ℝ`. -/
theorem algIndep_mvPoly_of_jacobian_det_eval_ne_zero {n : ℕ}
    (J : Fin n → MvPolynomial (Fin n) ℝ) (x₀ : Fin n → ℝ)
    (hdet : (Matrix.of fun j i : Fin n => eval x₀ (pderiv j (J i))).det ≠ 0) :
    AlgebraicIndependent ℝ J := by
  apply algIndep_mvPoly_of_jacobian_det_ne_zero
  intro h0
  apply hdet
  have hmap : (Matrix.of fun j i : Fin n => eval x₀ (pderiv j (J i))) =
      (eval x₀).mapMatrix (jacMatrix J) := rfl
  rw [hmap, ← RingHom.map_det, h0, map_zero]

/-- The `(h + 1)`-tuple of polynomials in `MvPolynomial (Fin (h + 1)) ℝ` representing the
order-`(h - 1)` jet `(s, towerGen h, ..., (towerGen h)^{(h - 1)})` (`h ≥ 1`). -/
noncomputable def odeJetPolyPred (h : ℕ) : Fin (h + 1) → MvPolynomial (Fin (h + 1)) ℝ :=
  fun j => if (j : ℕ) = 0 then X 0 else jetPoly h ((j : ℕ) - 1)

theorem odeJet_pred_eq_eval_odeJetPolyPred (m : ℕ) (j : Fin (m + 2)) (s : ℝ) :
    odeJet m (towerGen (m + 1)) j s =
      eval (fun i : Fin (m + 2) => sScale i.1 s) (odeJetPolyPred (m + 1) j) := by
  dsimp only [odeJet, odeJetPolyPred]
  split_ifs with hj
  · simp [sScale_zero]
  · exact iteratedDeriv_towerGen_eq_eval_jetPoly (m + 1) ((j : ℕ) - 1) s

/-- Bridge lemma: algebraic independence of `odeJetPolyPred (m + 1)` implies algebraic
independence of the analytic jet `odeJet m (towerGen (m + 1))` over `ℝ`. -/
theorem algIndep_odeJet_of_algIndep_odeJetPolyPred (m : ℕ)
    (hJ : AlgebraicIndependent ℝ (odeJetPolyPred (m + 1))) :
    AlgebraicIndependent ℝ (odeJet m (towerGen (m + 1))) := by
  rw [algebraicIndependent_iff]
  intro P hP
  apply (algebraicIndependent_iff.mp hJ) P
  apply (algebraicIndependent_iff.mp (algIndep_sScale (m + 1))) (aeval (odeJetPolyPred (m + 1)) P)
  ext s
  have hs := congrFun hP s
  rw [aeval_fun_apply_ring, Pi.zero_apply] at hs
  rw [aeval_fun_apply_ring, Pi.zero_apply, eval_aeval_mvPoly]
  have hfun : (fun j : Fin (m + 2) =>
        eval (fun i : Fin (m + 2) => sScale i.1 s) (odeJetPolyPred (m + 1) j)) =
      (fun j : Fin (m + 2) => odeJet m (towerGen (m + 1)) j s) := by
    ext j
    exact (odeJet_pred_eq_eval_odeJetPolyPred m j s).symm
  rwa [hfun]

/-! ## Section 4: Lower Bounds (`¬ SatisfiesAlgOde (h - 1) (towerGen h)`) & Exact Minimal Order (`h = 1..4`) -/

/-- Test point `s = 0, f_1 = ⋯ = f_h = 1` for Jacobian determinant evaluation. -/
def xZeroOne (h : ℕ) : Fin (h + 1) → ℝ :=
  fun i => if (i : ℕ) = 0 then 0 else 1

/-- Evaluation at `xZeroOne h`. -/
noncomputable def evalAt (h : ℕ) (P : MvPolynomial (Fin (h + 1)) ℝ) : ℝ :=
  eval (xZeroOne h) P

/-- Partial derivative `∂/∂X_j` evaluated at `xZeroOne h`. -/
noncomputable def evalPDeriv (h : ℕ) (j : Fin (h + 1)) (P : MvPolynomial (Fin (h + 1)) ℝ) : ℝ :=
  eval (xZeroOne h) (pderiv j P)

@[simp] theorem evalAt_zero (h : ℕ) : evalAt h 0 = 0 := map_zero _
@[simp] theorem evalAt_one (h : ℕ) : evalAt h 1 = 1 := map_one _
@[simp] theorem evalAt_add (h : ℕ) (p q : MvPolynomial (Fin (h + 1)) ℝ) :
    evalAt h (p + q) = evalAt h p + evalAt h q := map_add _ p q
@[simp] theorem evalAt_mul (h : ℕ) (p q : MvPolynomial (Fin (h + 1)) ℝ) :
    evalAt h (p * q) = evalAt h p * evalAt h q := map_mul _ p q
@[simp] theorem evalAt_X (h : ℕ) (i : Fin (h + 1)) :
    evalAt h (X i) = if (i : ℕ) = 0 then 0 else 1 := by simp [evalAt, xZeroOne]
@[simp] theorem evalAt_LPoly (h m : ℕ) : evalAt h (LPoly h m) = 1 := by
  cases m <;> simp [LPoly]

@[simp] theorem evalPDeriv_zero (h : ℕ) (j : Fin (h + 1)) : evalPDeriv h j 0 = 0 := by
  simp [evalPDeriv]
@[simp] theorem evalPDeriv_one (h : ℕ) (j : Fin (h + 1)) : evalPDeriv h j 1 = 0 := by
  simp [evalPDeriv]
@[simp] theorem evalPDeriv_add (h : ℕ) (j : Fin (h + 1)) (p q : MvPolynomial (Fin (h + 1)) ℝ) :
    evalPDeriv h j (p + q) = evalPDeriv h j p + evalPDeriv h j q := by
  simp [evalPDeriv]
@[simp] theorem evalPDeriv_mul (h : ℕ) (j : Fin (h + 1)) (p q : MvPolynomial (Fin (h + 1)) ℝ) :
    evalPDeriv h j (p * q) = evalPDeriv h j p * evalAt h q + evalAt h p * evalPDeriv h j q := by
  simp [evalPDeriv, evalAt]
  ring
@[simp] theorem evalPDeriv_X (h : ℕ) (j i : Fin (h + 1)) :
    evalPDeriv h j (X i) = if i = j then 1 else 0 := by
  simp only [evalPDeriv, pderiv_X, Pi.single_apply]
  split_ifs with h1
  · subst h1; simp
  · simp

theorem evalPDeriv_odeJetPolyPred_one (j i : Fin 2) :
    evalPDeriv 1 j (odeJetPolyPred 1 i) = ![![1, 0], ![0, 1]] j i := by
  fin_cases i <;> fin_cases j <;>
    simp [odeJetPolyPred, jetPoly, varTower]

theorem det_jac_odeJetPolyPred_one :
    (Matrix.of fun j i : Fin 2 => eval (xZeroOne 1) (pderiv j (odeJetPolyPred 1 i))).det ≠ 0 := by
  have hmat : (Matrix.of fun j i : Fin 2 => eval (xZeroOne 1) (pderiv j (odeJetPolyPred 1 i))) =
      Matrix.of ![![1, 0], ![0, 1]] := by
    ext j i
    exact evalPDeriv_odeJetPolyPred_one j i
  rw [hmat, Matrix.det_fin_two]
  norm_num

/-- For `h = 1`, `(s, towerGen 1 s)` are algebraically independent over `ℝ`. -/
theorem algIndep_odeJet_zero_towerGen_one :
    AlgebraicIndependent ℝ (odeJet 0 (towerGen 1)) :=
  algIndep_odeJet_of_algIndep_odeJetPolyPred 0
    (algIndep_mvPoly_of_jacobian_det_eval_ne_zero (odeJetPolyPred 1) (xZeroOne 1)
      det_jac_odeJetPolyPred_one)

/-- `towerGen 1` satisfies NO order-0 algebraic ODE over `ℝ`. -/
theorem not_satisfiesAlgOde_zero_towerGen_one : ¬ SatisfiesAlgOde 0 (towerGen 1) := by
  rw [satisfiesAlgOde_iff_not_algIndep]
  exact not_not.mpr algIndep_odeJet_zero_towerGen_one

theorem evalPDeriv_odeJetPolyPred_two (j i : Fin 3) :
    evalPDeriv 2 j (odeJetPolyPred 2 i) = ![![1, 0, 1], ![0, 0, 1], ![0, 1, 1]] j i := by
  fin_cases i <;> fin_cases j <;>
    simp [odeJetPolyPred, jetPoly, varDeriv, LPoly, varTower]

theorem det_jac_odeJetPolyPred_two :
    (Matrix.of fun j i : Fin 3 => eval (xZeroOne 2) (pderiv j (odeJetPolyPred 2 i))).det ≠ 0 := by
  have hmat : (Matrix.of fun j i : Fin 3 => eval (xZeroOne 2) (pderiv j (odeJetPolyPred 2 i))) =
      Matrix.of ![![1, 0, 1], ![0, 0, 1], ![0, 1, 1]] := by
    ext j i
    exact evalPDeriv_odeJetPolyPred_two j i
  rw [hmat, Matrix.det_fin_three]
  norm_num

/-- For `h = 2`, `(s, towerGen 2, (towerGen 2)')` are algebraically independent over `ℝ`. -/
theorem algIndep_odeJet_one_towerGen_two :
    AlgebraicIndependent ℝ (odeJet 1 (towerGen 2)) :=
  algIndep_odeJet_of_algIndep_odeJetPolyPred 1
    (algIndep_mvPoly_of_jacobian_det_eval_ne_zero (odeJetPolyPred 2) (xZeroOne 2)
      det_jac_odeJetPolyPred_two)

/-- `towerGen 2` satisfies NO order-1 algebraic ODE over `ℝ`. -/
theorem not_satisfiesAlgOde_one_towerGen_two : ¬ SatisfiesAlgOde 1 (towerGen 2) := by
  rw [satisfiesAlgOde_iff_not_algIndep]
  exact not_not.mpr algIndep_odeJet_one_towerGen_two

theorem evalPDeriv_odeJetPolyPred_three (j i : Fin 4) :
    evalPDeriv 3 j (odeJetPolyPred 3 i) =
      ![![1, 0, 1, 7], ![0, 0, 0, 2], ![0, 0, 1, 4], ![0, 1, 1, 3]] j i := by
  fin_cases i <;> fin_cases j <;>
    simp [odeJetPolyPred, jetPoly, varDeriv, LPoly, varTower] <;>
    norm_num

theorem det_jac_odeJetPolyPred_three :
    (Matrix.of fun j i : Fin 4 => eval (xZeroOne 3) (pderiv j (odeJetPolyPred 3 i))).det ≠ 0 := by
  have hmat : (Matrix.of fun j i : Fin 4 => eval (xZeroOne 3) (pderiv j (odeJetPolyPred 3 i))) =
      Matrix.of ![![1, 0, 1, 7], ![0, 0, 0, 2], ![0, 0, 1, 4], ![0, 1, 1, 3]] := by
    ext j i
    exact evalPDeriv_odeJetPolyPred_three j i
  rw [hmat, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]

/-- For `h = 3`, `(s, towerGen 3, (towerGen 3)', (towerGen 3)'')` are algebraically independent over `ℝ`. -/
theorem algIndep_odeJet_two_towerGen_three :
    AlgebraicIndependent ℝ (odeJet 2 (towerGen 3)) :=
  algIndep_odeJet_of_algIndep_odeJetPolyPred 2
    (algIndep_mvPoly_of_jacobian_det_eval_ne_zero (odeJetPolyPred 3) (xZeroOne 3)
      det_jac_odeJetPolyPred_three)

/-- `towerGen 3` satisfies NO order-2 algebraic ODE over `ℝ`. -/
theorem not_satisfiesAlgOde_two_towerGen_three : ¬ SatisfiesAlgOde 2 (towerGen 3) := by
  rw [satisfiesAlgOde_iff_not_algIndep]
  exact not_not.mpr algIndep_odeJet_two_towerGen_three

theorem evalPDeriv_odeJetPolyPred_four (j i : Fin 5) :
    evalPDeriv 4 j (odeJetPolyPred 4 i) =
      ![![1, 0, 1, 7, 61],
        ![0, 0, 0, 0, 6],
        ![0, 0, 0, 2, 18],
        ![0, 0, 1, 4, 24],
        ![0, 1, 1, 3, 16]] j i := by
  fin_cases i <;> fin_cases j <;>
    simp [odeJetPolyPred, jetPoly, varDeriv, LPoly, varTower] <;>
    norm_num

theorem det_jac_odeJetPolyPred_four :
    (Matrix.of fun j i : Fin 5 => eval (xZeroOne 4) (pderiv j (odeJetPolyPred 4 i))).det ≠ 0 := by
  have hmat : (Matrix.of fun j i : Fin 5 => eval (xZeroOne 4) (pderiv j (odeJetPolyPred 4 i))) =
      Matrix.of ![![1, 0, 1, 7, 61],
        ![0, 0, 0, 0, 6],
        ![0, 0, 0, 2, 18],
        ![0, 0, 1, 4, 24],
        ![0, 1, 1, 3, 16]] := by
    ext j i
    exact evalPDeriv_odeJetPolyPred_four j i
  rw [hmat, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four,
    Matrix.submatrix, Fin.succAbove, Fin.sum_univ_three]

/-- For `h = 4`, `(s, towerGen 4, (towerGen 4)', (towerGen 4)'', (towerGen 4)''')` are
algebraically independent over `ℝ`. -/
theorem algIndep_odeJet_three_towerGen_four :
    AlgebraicIndependent ℝ (odeJet 3 (towerGen 4)) :=
  algIndep_odeJet_of_algIndep_odeJetPolyPred 3
    (algIndep_mvPoly_of_jacobian_det_eval_ne_zero (odeJetPolyPred 4) (xZeroOne 4)
      det_jac_odeJetPolyPred_four)

/-- `towerGen 4` satisfies NO order-3 algebraic ODE over `ℝ`. -/
theorem not_satisfiesAlgOde_three_towerGen_four : ¬ SatisfiesAlgOde 3 (towerGen 4) := by
  rw [satisfiesAlgOde_iff_not_algIndep]
  exact not_not.mpr algIndep_odeJet_three_towerGen_four

/-- **Part 2 — Exact Lower Bounds (`h = 1, 2, 3, 4`):**
For every `h ∈ {1, 2, 3, 4}`, `towerGen h` satisfies NO algebraic ODE of order `h - 1`. -/
theorem not_satisfiesAlgOde_pred_one_to_four :
    ∀ h ∈ ({1, 2, 3, 4} : Set ℕ), ¬ SatisfiesAlgOde (h - 1) (towerGen h) := by
  intro h hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact not_satisfiesAlgOde_zero_towerGen_one
  · exact not_satisfiesAlgOde_one_towerGen_two
  · exact not_satisfiesAlgOde_two_towerGen_three
  · exact not_satisfiesAlgOde_three_towerGen_four

/-- Exact algebraic ODE order characterization for `towerGen 1`: minimal order `= 1`. -/
theorem satisfiesAlgOde_towerGen_one_iff (r : ℕ) :
    SatisfiesAlgOde r (towerGen 1) ↔ 1 ≤ r := by
  constructor
  · intro hr
    by_contra hlt
    have hr0 : r = 0 := by omega
    subst hr0
    exact not_satisfiesAlgOde_zero_towerGen_one hr
  · intro hr
    exact satisfiesAlgOde_mono hr satisfiesAlgOde_towerGen_one_explicit

/-- Exact algebraic ODE order characterization for `towerGen 2`: minimal order `= 2`. -/
theorem satisfiesAlgOde_towerGen_two_iff (r : ℕ) :
    SatisfiesAlgOde r (towerGen 2) ↔ 2 ≤ r := by
  constructor
  · intro hr
    by_contra hlt
    have hr1 : r ≤ 1 := by omega
    exact not_satisfiesAlgOde_one_towerGen_two (satisfiesAlgOde_mono hr1 hr)
  · intro hr
    exact satisfiesAlgOde_mono hr satisfiesAlgOde_towerGen_two_explicit

/-- Exact algebraic ODE order characterization for `towerGen 3`: minimal order `= 3`. -/
theorem satisfiesAlgOde_towerGen_three_iff (r : ℕ) :
    SatisfiesAlgOde r (towerGen 3) ↔ 3 ≤ r := by
  constructor
  · intro hr
    by_contra hlt
    have hr2 : r ≤ 2 := by omega
    exact not_satisfiesAlgOde_two_towerGen_three (satisfiesAlgOde_mono hr2 hr)
  · intro hr
    exact satisfiesAlgOde_mono hr satisfiesAlgOde_towerGen_three

/-- Exact algebraic ODE order characterization for `towerGen 4`: minimal order `= 4`. -/
theorem satisfiesAlgOde_towerGen_four_iff (r : ℕ) :
    SatisfiesAlgOde r (towerGen 4) ↔ 4 ≤ r := by
  constructor
  · intro hr
    by_contra hlt
    have hr3 : r ≤ 3 := by omega
    exact not_satisfiesAlgOde_three_towerGen_four (satisfiesAlgOde_mono hr3 hr)
  · intro hr
    exact satisfiesAlgOde_mono hr satisfiesAlgOde_towerGen_four

/-- **Main Exact Minimal Algebraic ODE Order Theorem (`h = 1, 2, 3, 4`):**
For every height `h ∈ {1, 2, 3, 4}`, `towerGen h` satisfies a nontrivial nonlinear algebraic ODE
of order `h` and satisfies NO algebraic ODE of any order `r < h`. -/
theorem minimal_alg_ode_order_one_to_four :
    ∀ h ∈ ({1, 2, 3, 4} : Set ℕ),
      SatisfiesAlgOde h (towerGen h) ∧ ∀ r < h, ¬ SatisfiesAlgOde r (towerGen h) := by
  intro h hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact ⟨satisfiesAlgOde_towerGen_one_explicit,
      fun r hr hode => by have := (satisfiesAlgOde_towerGen_one_iff r).mp hode; omega⟩
  · exact ⟨satisfiesAlgOde_towerGen_two_explicit,
      fun r hr hode => by have := (satisfiesAlgOde_towerGen_two_iff r).mp hode; omega⟩
  · exact ⟨satisfiesAlgOde_towerGen_three,
      fun r hr hode => by have := (satisfiesAlgOde_towerGen_three_iff r).mp hode; omega⟩
  · exact ⟨satisfiesAlgOde_towerGen_four,
      fun r hr hode => by have := (satisfiesAlgOde_towerGen_four_iff r).mp hode; omega⟩

/-! ## Section 5: Part 3 — O3 Controls & Contrast with Linear ODE Order (`W7-A1`) -/

/-- **O3 Control (`h = 0`):** `towerGen 0 = 1` satisfies the order-0 algebraic ODE `y - 1 = 0`. -/
theorem satisfiesAlgOde_towerGen_zero : SatisfiesAlgOde 0 (towerGen 0) := by
  refine ⟨X 1 - 1, ?_, fun s => ?_⟩
  · intro h0
    have h1 : eval ![0, 0] (X 1 - 1 : MvPolynomial (Fin 2) ℝ) = 0 := by rw [h0, map_zero]
    norm_num at h1
  · simp [iteratedDeriv_zero, towerGen_zero]

theorem satisfiesAlgOde_towerGen_zero_iff (r : ℕ) :
    SatisfiesAlgOde r (towerGen 0) :=
  satisfiesAlgOde_mono (Nat.zero_le r) satisfiesAlgOde_towerGen_zero

/-- **O3 True-Negative Control:** Order-0 algebraic ODE holds at `h = 0` (`y - 1 = 0`) and fails
strictly at every positive height `h ∈ {1, 2, 3, 4}`. -/
theorem o3_not_satisfiesAlgOde_zero_for_pos_heights :
    SatisfiesAlgOde 0 (towerGen 0) ∧
      ∀ h ∈ ({1, 2, 3, 4} : Set ℕ), ¬ SatisfiesAlgOde 0 (towerGen h) := by
  refine ⟨satisfiesAlgOde_towerGen_zero, fun h hh => ?_⟩
  have hmin := (minimal_alg_ode_order_one_to_four h hh).2 0
  rcases hh with rfl | rfl | rfl | rfl <;> exact hmin (by omega)

/-- `f : ℝ → ℝ` satisfies a nontrivial homogeneous linear ODE of order `r` with polynomial
coefficients over `ℝ[X]`. -/
def IsLinearOdeOfOrder (r : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ P : Fin (r + 1) → Polynomial ℝ, (∃ j : Fin (r + 1), P j ≠ 0) ∧
    ∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) f s = 0

noncomputable def polyToMv {r : ℕ} (P : Fin (r + 1) → Polynomial ℝ) :
    MvPolynomial (Fin (r + 2)) ℝ :=
  ∑ j : Fin (r + 1),
    (Polynomial.aeval (X (0 : Fin (r + 2))) (P j)) * X j.succ

theorem eval_polyToMv {r : ℕ} (P : Fin (r + 1) → Polynomial ℝ) (s : ℝ)
    (y : Fin (r + 1) → ℝ) :
    eval (Fin.cons s y) (polyToMv P) = ∑ j : Fin (r + 1), (P j).eval s * y j := by
  simp only [polyToMv, map_sum, map_mul, eval_X, Fin.cons_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : eval (Fin.cons s y) (Polynomial.aeval (X (0 : Fin (r + 2))) (P j)) = (P j).eval s := by
    induction P j using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a => simp [Polynomial.aeval_monomial]
  rw [h1]

theorem poly_eq_zero_of_forall_eval (P : Polynomial ℝ) (h : ∀ s : ℝ, P.eval s = 0) : P = 0 :=
  Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (fun (a b : Fin (P.natDegree + 1)) hab => Fin.ext (by exact_mod_cast hab))
    (fun m => h (m : ℝ)) (by simp)

theorem polyToMv_ne_zero {r : ℕ} {P : Fin (r + 1) → Polynomial ℝ} (hP : ∃ j, P j ≠ 0) :
    polyToMv P ≠ 0 := by
  intro h0
  rcases hP with ⟨j₀, hj₀⟩
  apply hj₀
  refine poly_eq_zero_of_forall_eval (P j₀) fun s => ?_
  have h1 := congrArg (eval (Fin.cons s (Pi.single j₀ 1))) h0
  rw [eval_polyToMv, map_zero] at h1
  simpa [Pi.single_apply] using h1

/-- Every homogeneous linear ODE of order `r` with polynomial coefficients is a special case of
an order-`r` algebraic ODE (`SatisfiesAlgOde r f`). -/
theorem satisfiesAlgOde_of_isLinearOdeOfOrder {r : ℕ} {f : ℝ → ℝ}
    (hlin : IsLinearOdeOfOrder r f) : SatisfiesAlgOde r f := by
  rcases hlin with ⟨P, hne, hode⟩
  refine ⟨polyToMv P, polyToMv_ne_zero hne, fun s => ?_⟩
  rw [odeJet_eq_cons, eval_polyToMv]
  exact hode s

/-- For `h ∈ {1, 2, 3, 4}`, `towerGen h` satisfies NO linear ODE of any order `r < h`. -/
theorem not_isLinearOdeOfOrder_of_lt_one_to_four :
    ∀ h ∈ ({1, 2, 3, 4} : Set ℕ), ∀ r < h, ¬ IsLinearOdeOfOrder r (towerGen h) := by
  intro h hh r hr hlin
  exact (minimal_alg_ode_order_one_to_four h hh).2 r hr
    (satisfiesAlgOde_of_isLinearOdeOfOrder hlin)

theorem eval_aeval_X_zero {n : ℕ} (P : Polynomial ℝ) (x : Fin (n + 1) → ℝ) :
    eval x (Polynomial.aeval (X (0 : Fin (n + 1))) P) = P.eval (x 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m a => simp [Polynomial.aeval_monomial]

/-- Even at order `r = 2` (where a nonlinear algebraic ODE exists via `polyOdeTwo`), `towerGen 2`
satisfies NO order-2 linear polynomial-coefficient ODE. -/
theorem not_isLinearOdeOfOrder_two_towerGen_two :
    ¬ IsLinearOdeOfOrder 2 (towerGen 2) := by
  rintro ⟨P, ⟨j₀, hj₀⟩, hode⟩
  let Q : MvPolynomial (Fin 3) ℝ :=
    ∑ j : Fin 3, Polynomial.aeval (X (0 : Fin 3)) (P j) * jetPoly 2 j.1
  have hQ : Q = 0 := by
    apply (algebraicIndependent_iff.mp (algIndep_sScale 2)) Q
    ext s
    rw [aeval_fun_apply_ring, Pi.zero_apply]
    dsimp only [Q]
    rw [map_sum]
    convert hode s using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, eval_aeval_X_zero, Fin.val_zero, sScale_zero,
      ← iteratedDeriv_towerGen_eq_eval_jetPoly 2 j.1 s]
  have hev : ∀ s t : ℝ,
      (P 0).eval s + (P 1).eval s * ((1 + s) * t) +
        (P 2).eval s * ((2 + s) * t + (1 + s) ^ 2 * t ^ 2) = 0 := by
    intro s t
    have h1 := congrArg (eval ![s, t, 1]) hQ
    simp only [Q, map_zero, Fin.sum_univ_three] at h1
    revert h1
    simp [jetPoly, varDeriv, LPoly, varTower, eval_aeval_X_zero]
    intro h1
    linear_combination h1
  have hP0 : ∀ s : ℝ, (P 0).eval s = 0 := fun s => by
    have := hev s 0
    linarith
  have hP2_pos : ∀ s : ℝ, 0 ≤ s → (P 2).eval s = 0 := by
    intro s hs
    have h0 := hP0 s
    have h1 := hev s 1
    have h2 := hev s (-1)
    have hsum : 2 * (1 + s) ^ 2 * (P 2).eval s = 0 := by linarith
    have h1s : 2 * (1 + s) ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hsum).resolve_left h1s
  have hP2 : P 2 = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P 2)
      (fun (a b : Fin ((P 2).natDegree + 1)) hab => Fin.ext (by exact_mod_cast hab))
      (fun m => hP2_pos (m : ℝ) (Nat.cast_nonneg m)) (by simp)
  have hP1_pos : ∀ s : ℝ, 0 ≤ s → (P 1).eval s = 0 := by
    intro s hs
    have h0 := hP0 s
    have h2 : (P 2).eval s = 0 := by simp [hP2]
    have h1 := hev s 1
    rw [h0, h2] at h1
    have hsum : (1 + s) * (P 1).eval s = 0 := by linarith
    have h1s : 1 + s ≠ 0 := by positivity
    exact (mul_eq_zero.mp hsum).resolve_left h1s
  have hP1 : P 1 = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P 1)
      (fun (a b : Fin ((P 1).natDegree + 1)) hab => Fin.ext (by exact_mod_cast hab))
      (fun m => hP1_pos (m : ℝ) (Nat.cast_nonneg m)) (by simp)
  have hP0_eq : P 0 = 0 := poly_eq_zero_of_forall_eval (P 0) hP0
  fin_cases j₀
  · exact hj₀ hP0_eq
  · exact hj₀ hP1
  · exact hj₀ hP2

/-- **Linear vs. Nonlinear ODE Separation Witness (`h = 2`):**
`towerGen 2` satisfies an explicit order-2 nonlinear algebraic ODE (`polyOdeTwo = 0`), fails
every order-1 algebraic ODE, and fails even order-2 linear polynomial-coefficient ODEs
(complementing `W7-A1`'s all-order linear failure). -/
theorem nonlinear_vs_linear_order_two_dichotomy :
    SatisfiesAlgOde 2 (towerGen 2) ∧
      ¬ SatisfiesAlgOde 1 (towerGen 2) ∧
      ¬ IsLinearOdeOfOrder 2 (towerGen 2) :=
  ⟨satisfiesAlgOde_towerGen_two_explicit,
    not_satisfiesAlgOde_one_towerGen_two,
    not_isLinearOdeOfOrder_two_towerGen_two⟩

end PiTower.Staging.W8A1MinimalAlgOdeOrder
