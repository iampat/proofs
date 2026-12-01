import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial
import PiTower.Verified.Defs

/-!
# Round 8 Wave 7 (`w7_a1_all_height_non_holonomic`): Unconditional All-Height Non-Holonomicity of Tetration Generating Functions (`h ≥ 2`) and Exact Phase Transition at `h = 1`

Track A (`tet4_pi`), generalizing Wave 6 (`PiTower.Staging.W6A3NonHolonomicF4`) from heights
`2, 3, 4` to **every** tower height `h : ℕ` by induction on `h`.

## Main Results

1. **Recursive Tower Generating Functions & Tetration Bridge (`Section 1`):**
   - `towerGen : ℕ → ℝ → ℝ` with `towerGen 0 s = 1` and `towerGen (h + 1) s = Real.exp (s * towerGen h s)`.
   - `towerGen_pos`, `towerGen_log_eq_tetration` (`towerGen h (Real.log b) = PiTower.tetration b h`),
     and `towerGen_log_pi_eq_tetration`.
   - Logarithmic-derivative chain `L : ℕ → ℝ → ℝ` with `L 0 s = 1`,
     `L (k + 1) s = 1 + s * L k s * towerGen k s`, `1 ≤ L k s` for `0 ≤ s`, and
     `hasDerivAt_towerGen_succ : HasDerivAt (towerGen (k + 1)) (L k s * towerGen k s * towerGen (k + 1) s) s`.

2. **Inductive Differential Ring Hierarchy `IsTowerPoly : ℕ → (ℝ → ℝ) → Prop` (`Section 2`):**
   - `IsTowerPoly 0 g` is `ℝ[s]` (`∃ P : Polynomial ℝ, ∀ s, g s = P.eval s`), and
     `IsTowerPoly (k + 1) g` is finite sums `∑ m < M, A m s * (towerGen (k + 1) s)^m` with
     `IsTowerPoly k (A m)`.
   - Proves closure under addition, finite sums, multiplication, polynomial multiplication,
     membership of `towerGen k` and `L (k + 1)`, global differentiability, and closure under `deriv`.

3. **All-Level Exponential Dominance (`Section 3`):**
   - Proves by induction on `k` that `towerGen (k + 1)` dominates every `IsTowerPoly k` function:
     `IsTowerPoly.tendsto_mul_towerGen_pow_div_towerGen_pow_atTop` and
     `IsTowerPoly.tendsto_div_towerGen_succ_atTop`.

4. **All-Height Jet Expansion & Leading-Term Decomposition (`Section 4`):**
   - `towerJetCoeff k n m` belongs to `IsTowerPoly k`, vanishes for `n < m`, has exact diagonal
     `(L (k + 1) s)^n`, and satisfies
     `iteratedDeriv n (towerGen (k + 2)) s = ∑ m ≤ n, towerJetCoeff k n m s * (towerGen (k + 1) s)^m * towerGen (k + 2) s`.

5. **Main All-Height Theorems & Phase Transition (`Section 5`):**
   - `not_holonomic_towerGen_inhom_all_heights` and `not_holonomic_towerGen_all_heights`: for EVERY
     `h ≥ 2`, `towerGen h` satisfies no nontrivial homogeneous or inhomogeneous linear ODE with
     polynomial coefficients of any order.
   - `holonomic_towerGen_iff : ∀ h : ℕ, IsHolonomic (towerGen h) ↔ h ≤ 1`: exact phase transition
     between `h = 0, 1` (holonomic) and all `h ≥ 2` (non-holonomic).
-/

namespace PiTower.Staging.W7A1AllHeightNonHolonomic

open Filter Topology Polynomial

/-! ## Section 1: Recursive Tower Generating Functions, Tetration Bridge & Derivative Chain -/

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

theorem one_le_towerGen : ∀ (h : ℕ) {s : ℝ}, 0 ≤ s → 1 ≤ towerGen h s
  | 0, _, _ => le_rfl
  | h + 1, s, hs => by
    have hprev : 0 ≤ towerGen h s := (towerGen_pos h s).le
    exact Real.one_le_exp (mul_nonneg hs hprev)

theorem exp_le_towerGen_succ (h : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp s ≤ towerGen (h + 1) s := by
  rw [towerGen_succ]
  exact Real.exp_le_exp.mpr (le_mul_of_one_le_right hs (one_le_towerGen h hs))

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
`L 0 s = 1` and `L (k + 1) s = 1 + s * L k s * towerGen k s`, so that
`d/ds (s * towerGen k s) = L k s * towerGen k s` and
`d/ds (towerGen (k + 1) s) = L k s * towerGen k s * towerGen (k + 1) s` for all `k : ℕ`. -/
noncomputable def L : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, s => 1 + s * L k s * towerGen k s

@[simp]
theorem L_zero (s : ℝ) : L 0 s = 1 := rfl

@[simp]
theorem L_succ (k : ℕ) (s : ℝ) : L (k + 1) s = 1 + s * L k s * towerGen k s := rfl

theorem one_le_L : ∀ (k : ℕ) {s : ℝ}, 0 ≤ s → 1 ≤ L k s
  | 0, _, _ => le_rfl
  | k + 1, s, hs => by
    have hLk : 0 ≤ L k s := le_trans zero_le_one (one_le_L k hs)
    have htk : 0 ≤ towerGen k s := (towerGen_pos k s).le
    have hmul : 0 ≤ s * L k s * towerGen k s := by positivity
    rw [L_succ]
    linarith

/-- Exact derivative of `w ↦ w * towerGen k w` and `w ↦ towerGen (k + 1) w` for all `k : ℕ`. -/
theorem hasDerivAt_mul_towerGen : ∀ (k : ℕ) (s : ℝ),
    HasDerivAt (fun w : ℝ => w * towerGen k w) (L k s * towerGen k s) s
  | 0, s => by
    convert hasDerivAt_id s using 1
    · funext w
      simp [towerGen]
    · simp [L, towerGen]
  | k + 1, s => by
    have hprev : HasDerivAt (fun w : ℝ => w * towerGen k w) (L k s * towerGen k s) s :=
      hasDerivAt_mul_towerGen k s
    have hgen : HasDerivAt (towerGen (k + 1)) (L k s * towerGen k s * towerGen (k + 1) s) s := by
      convert hprev.exp using 1
      · funext w
        rw [towerGen_succ]
      · rw [towerGen_succ]
        ring
    have hmul : HasDerivAt (fun w : ℝ => w * towerGen (k + 1) w)
        (1 * towerGen (k + 1) s + s * (L k s * towerGen k s * towerGen (k + 1) s)) s :=
      (hasDerivAt_id s).mul hgen
    convert hmul using 1
    rw [L_succ]
    ring

/-- Exact derivative of `towerGen (k + 1)`:
`(towerGen (k + 1))'(s) = L k s * towerGen k s * towerGen (k + 1) s`. -/
theorem hasDerivAt_towerGen_succ (k : ℕ) (s : ℝ) :
    HasDerivAt (towerGen (k + 1)) (L k s * towerGen k s * towerGen (k + 1) s) s := by
  convert (hasDerivAt_mul_towerGen k s).exp using 1
  · funext w
    rw [towerGen_succ]
  · rw [towerGen_succ]
    ring

/-- Exact derivative of `w ↦ (towerGen (k + 1) w) ^ m`:
`d/ds ((towerGen (k + 1) s)^m) = m * L k s * towerGen k s * (towerGen (k + 1) s)^m`. -/
theorem hasDerivAt_towerGen_succ_pow (k m : ℕ) (s : ℝ) :
    HasDerivAt (fun w : ℝ => (towerGen (k + 1) w) ^ m)
      ((m : ℝ) * L k s * towerGen k s * (towerGen (k + 1) s) ^ m) s := by
  have hlin : HasDerivAt (fun w : ℝ => (m : ℝ) * (w * towerGen k w))
      ((m : ℝ) * (L k s * towerGen k s)) s :=
    (hasDerivAt_mul_towerGen k s).const_mul (m : ℝ)
  have hexp : HasDerivAt (fun w : ℝ => Real.exp ((m : ℝ) * (w * towerGen k w)))
      (Real.exp ((m : ℝ) * (s * towerGen k s)) * ((m : ℝ) * (L k s * towerGen k s))) s :=
    hlin.exp
  convert hexp using 1
  · funext w
    rw [towerGen_succ, Real.exp_nat_mul]
  · rw [towerGen_succ, Real.exp_nat_mul]
    ring

/-! ## Section 2: Inductive Differential Ring Hierarchy `IsTowerPoly` -/

/-- Inductive differential ring hierarchy `IsTowerPoly k g` representing `ℝ[s, f₁, ..., f_k]`:
- `IsTowerPoly 0 g` means `g` agrees everywhere with a polynomial `P ∈ ℝ[X]`.
- `IsTowerPoly (k + 1) g` means `g` is a finite sum `∑ m < M, A m s * (towerGen (k + 1) s)^m`
  with coefficients `A m` in `IsTowerPoly k`. -/
def IsTowerPoly : ℕ → (ℝ → ℝ) → Prop
  | 0, g => ∃ P : Polynomial ℝ, ∀ s : ℝ, g s = P.eval s
  | k + 1, g =>
      ∃ (M : ℕ) (A : ℕ → (ℝ → ℝ)), (∀ m, IsTowerPoly k (A m)) ∧
        ∀ s : ℝ, g s = ∑ m ∈ Finset.range M, A m s * (towerGen (k + 1) s) ^ m

theorem IsTowerPoly.congr : ∀ {k : ℕ} {g₁ g₂ : ℝ → ℝ},
    (∀ s : ℝ, g₁ s = g₂ s) → IsTowerPoly k g₁ → IsTowerPoly k g₂
  | 0, _, _, h_eq, ⟨P, hP⟩ => ⟨P, fun s => by rw [← h_eq s, hP s]⟩
  | _ + 1, _, _, h_eq, ⟨M, A, hA, hsum⟩ => ⟨M, A, hA, fun s => by rw [← h_eq s, hsum s]⟩

theorem IsTowerPoly.zero : ∀ k : ℕ, IsTowerPoly k (fun _ => 0)
  | 0 => ⟨0, fun _ => by simp⟩
  | k + 1 => ⟨0, fun _ _ => 0, fun _ => IsTowerPoly.zero k, fun _ => by simp⟩

theorem IsTowerPoly.of_poly : ∀ (k : ℕ) (P : Polynomial ℝ), IsTowerPoly k (fun s => P.eval s)
  | 0, P => ⟨P, fun _ => rfl⟩
  | k + 1, P => ⟨1, fun _ s => P.eval s, fun _ => IsTowerPoly.of_poly k P, fun s => by simp⟩

theorem IsTowerPoly.const (k : ℕ) (c : ℝ) : IsTowerPoly k (fun _ => c) :=
  (IsTowerPoly.of_poly k (Polynomial.C c)).congr (fun s => by simp)

theorem IsTowerPoly.of_succ {k : ℕ} {g : ℝ → ℝ} (hg : IsTowerPoly k g) :
    IsTowerPoly (k + 1) g :=
  ⟨1, fun _ => g, fun _ => hg, fun s => by simp⟩

theorem isTowerPoly_extend {k M : ℕ} (A : ℕ → (ℝ → ℝ)) (N : ℕ) (hMN : M ≤ N) (s : ℝ) :
    ∑ m ∈ Finset.range M, A m s * (towerGen (k + 1) s) ^ m =
      ∑ m ∈ Finset.range N, (if m < M then A m s else 0) * (towerGen (k + 1) s) ^ m := by
  rw [← Finset.sum_subset (Finset.range_mono hMN)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hlt : m < M := Finset.mem_range.mp hm
    simp [hlt]
  · intro m _ hm
    have hlt : ¬ m < M := by simpa [Finset.mem_range] using hm
    simp [hlt]

theorem IsTowerPoly.add : ∀ {k : ℕ} {g₁ g₂ : ℝ → ℝ},
    IsTowerPoly k g₁ → IsTowerPoly k g₂ → IsTowerPoly k (fun s => g₁ s + g₂ s)
  | 0, g₁, g₂, ⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩ =>
    ⟨P₁ + P₂, fun s => by dsimp only; rw [hP₁ s, hP₂ s, Polynomial.eval_add]⟩
  | k + 1, _, _, ⟨M₁, A₁, hA₁, hg₁⟩, ⟨M₂, A₂, hA₂, hg₂⟩ => by
    let A : ℕ → (ℝ → ℝ) := fun m s =>
      (if m < M₁ then A₁ m else fun _ => 0) s + (if m < M₂ then A₂ m else fun _ => 0) s
    have hA : ∀ m, IsTowerPoly k (A m) := by
      intro m
      have h1 : IsTowerPoly k (if m < M₁ then A₁ m else fun _ => 0) := by
        by_cases hm : m < M₁
        · simp [hm, hA₁ m]
        · simp [hm, IsTowerPoly.zero k]
      have h2 : IsTowerPoly k (if m < M₂ then A₂ m else fun _ => 0) := by
        by_cases hm : m < M₂
        · simp [hm, hA₂ m]
        · simp [hm, IsTowerPoly.zero k]
      exact IsTowerPoly.add h1 h2
    refine ⟨max M₁ M₂, A, hA, fun s => ?_⟩
    dsimp only
    rw [hg₁ s, hg₂ s, isTowerPoly_extend (k := k) A₁ (max M₁ M₂) (le_max_left _ _) s,
      isTowerPoly_extend (k := k) A₂ (max M₁ M₂) (le_max_right _ _) s, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [A]
    split_ifs <;> ring

theorem IsTowerPoly.finset_sum {k : ℕ} {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ S, IsTowerPoly k (F i)) :
    IsTowerPoly k (fun s => ∑ i ∈ S, F i s) := by
  induction S using Finset.induction_on with
  | empty => simpa using IsTowerPoly.zero k
  | @insert a S ha ih =>
    have hrest : IsTowerPoly k (fun s => ∑ i ∈ S, F i s) :=
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have ha_mem : IsTowerPoly k (F a) := hF a (Finset.mem_insert_self a S)
    exact (ha_mem.add hrest).congr fun s => (Finset.sum_insert ha).symm

theorem IsTowerPoly.towerGen_succ_mul {k : ℕ} {g : ℝ → ℝ} (hg : IsTowerPoly (k + 1) g) :
    IsTowerPoly (k + 1) (fun s => towerGen (k + 1) s * g s) := by
  rcases hg with ⟨M, A, hA, hg_eq⟩
  let A' : ℕ → (ℝ → ℝ) := fun m => match m with | 0 => fun _ => 0 | j + 1 => A j
  have hA' : ∀ m, IsTowerPoly k (A' m) := by
    intro m
    cases m with
    | zero => exact IsTowerPoly.zero k
    | succ j => exact hA j
  refine ⟨M + 1, A', hA', fun s => ?_⟩
  dsimp only
  rw [Finset.sum_range_succ', zero_mul, add_zero, hg_eq s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp [A']
  rw [pow_succ']
  ring

theorem IsTowerPoly.towerGen_succ_pow_mul {k : ℕ} : ∀ (m : ℕ) {g : ℝ → ℝ},
    IsTowerPoly (k + 1) g → IsTowerPoly (k + 1) (fun s => (towerGen (k + 1) s) ^ m * g s)
  | 0, _, hg => hg.congr (fun s => by simp)
  | m + 1, g, hg =>
    ((IsTowerPoly.towerGen_succ_pow_mul m hg).towerGen_succ_mul).congr fun s => by
      rw [pow_succ']
      ring

theorem IsTowerPoly.mul : ∀ {k : ℕ} {g₁ g₂ : ℝ → ℝ},
    IsTowerPoly k g₁ → IsTowerPoly k g₂ → IsTowerPoly k (fun s => g₁ s * g₂ s)
  | 0, g₁, g₂, ⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩ =>
    ⟨P₁ * P₂, fun s => by dsimp only; rw [hP₁ s, hP₂ s, Polynomial.eval_mul]⟩
  | k + 1, g₁, g₂, ⟨M₁, A₁, hA₁, hg₁⟩, hg₂ => by
    have hcoeff_mul : ∀ {C g : ℝ → ℝ}, IsTowerPoly k C → IsTowerPoly (k + 1) g →
        IsTowerPoly (k + 1) (fun s => C s * g s) := by
      intro C g hC ⟨M, A, hA, hg_eq⟩
      refine ⟨M, fun m s => C s * A m s, fun m => IsTowerPoly.mul hC (hA m), fun s => ?_⟩
      dsimp only
      rw [hg_eq s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have hsum : IsTowerPoly (k + 1) (fun s => ∑ m ∈ Finset.range M₁,
        A₁ m s * ((towerGen (k + 1) s) ^ m * g₂ s)) :=
      IsTowerPoly.finset_sum (Finset.range M₁)
        (fun m s => A₁ m s * ((towerGen (k + 1) s) ^ m * g₂ s))
        fun m _ => hcoeff_mul (hA₁ m) (hg₂.towerGen_succ_pow_mul m)
    exact hsum.congr fun s => by
      rw [hg₁ s, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring

theorem IsTowerPoly.coeff_mul {k : ℕ} {C g : ℝ → ℝ} (hC : IsTowerPoly k C)
    (hg : IsTowerPoly (k + 1) g) : IsTowerPoly (k + 1) (fun s => C s * g s) :=
  hC.of_succ.mul hg

theorem IsTowerPoly.poly_mul {k : ℕ} (P : Polynomial ℝ) {g : ℝ → ℝ} (hg : IsTowerPoly k g) :
    IsTowerPoly k (fun s => P.eval s * g s) :=
  (IsTowerPoly.of_poly k P).mul hg

theorem IsTowerPoly.towerGen_mem : ∀ k : ℕ, IsTowerPoly k (towerGen k)
  | 0 => (IsTowerPoly.const 0 1).congr fun _ => rfl
  | k + 1 => ((IsTowerPoly.const (k + 1) 1).towerGen_succ_mul).congr fun s => by simp

theorem IsTowerPoly.L_mem : ∀ k : ℕ, IsTowerPoly k (L k)
  | 0 => (IsTowerPoly.const 0 1).congr fun _ => rfl
  | k + 1 => by
    have hterm : IsTowerPoly k (fun s => s * L k s * towerGen k s) := by
      have h1 : IsTowerPoly k (fun s => (Polynomial.X).eval s * L k s) :=
        (IsTowerPoly.of_poly k Polynomial.X).mul (IsTowerPoly.L_mem k)
      have h2 := h1.mul (IsTowerPoly.towerGen_mem k)
      exact h2.congr fun s => by simp [mul_assoc]
    have hsucc : IsTowerPoly k (L (k + 1)) :=
      ((IsTowerPoly.const k 1).add hterm).congr fun s => by simp [L_succ]
    exact hsucc.of_succ

theorem IsTowerPoly.L_succ_mem (k : ℕ) : IsTowerPoly k (L (k + 1)) := by
  have hterm : IsTowerPoly k (fun s => s * L k s * towerGen k s) := by
    have h1 : IsTowerPoly k (fun s => (Polynomial.X).eval s * L k s) :=
      (IsTowerPoly.of_poly k Polynomial.X).mul (IsTowerPoly.L_mem k)
    have h2 := h1.mul (IsTowerPoly.towerGen_mem k)
    exact h2.congr fun s => by simp [mul_assoc]
  exact ((IsTowerPoly.const k 1).add hterm).congr fun s => by simp [L_succ]

/-- Every `IsTowerPoly k` function is everywhere differentiable and closed under `deriv`. -/
theorem IsTowerPoly.hasDerivAt_and_deriv :
    ∀ {k : ℕ} {g : ℝ → ℝ}, IsTowerPoly k g →
      (∀ s : ℝ, HasDerivAt g (deriv g s) s) ∧ IsTowerPoly k (deriv g)
  | 0, g, ⟨P, hP⟩ => by
    have hhas : ∀ s : ℝ, HasDerivAt g ((Polynomial.derivative P).eval s) s := by
      intro s
      have hfun : g = fun w => P.eval w := funext hP
      rw [hfun]
      exact P.hasDerivAt s
    refine ⟨fun s => ?_, ⟨Polynomial.derivative P, fun s => (hhas s).deriv⟩⟩
    rw [(hhas s).deriv]
    exact hhas s
  | k + 1, g, ⟨M, A, hA, hg_eq⟩ => by
    let B : ℕ → (ℝ → ℝ) := fun m s =>
      deriv (A m) s + (m : ℝ) * L k s * towerGen k s * A m s
    have hB : ∀ m, IsTowerPoly k (B m) := by
      intro m
      have hA_deriv : IsTowerPoly k (deriv (A m)) :=
        (IsTowerPoly.hasDerivAt_and_deriv (hA m)).2
      have hA_mul : IsTowerPoly k (fun s => (m : ℝ) * L k s * towerGen k s * A m s) := by
        have h1 := (IsTowerPoly.const k (m : ℝ)).mul (IsTowerPoly.L_mem k)
        have h2 := h1.mul (IsTowerPoly.towerGen_mem k)
        have h3 := h2.mul (hA m)
        exact h3.congr fun s => by ring
      exact hA_deriv.add hA_mul
    have hhas : ∀ s : ℝ,
        HasDerivAt g (∑ m ∈ Finset.range M, B m s * (towerGen (k + 1) s) ^ m) s := by
      intro s
      have hfun : g = fun w => ∑ m ∈ Finset.range M, A m w * (towerGen (k + 1) w) ^ m :=
        funext hg_eq
      rw [hfun]
      refine HasDerivAt.fun_sum fun m _ => ?_
      have hAm := (IsTowerPoly.hasDerivAt_and_deriv (hA m)).1 s
      have hterm := hAm.mul (hasDerivAt_towerGen_succ_pow k m s)
      convert hterm using 1
      dsimp [B]
      ring
    refine ⟨fun s => ?_, ⟨M, B, hB, fun s => (hhas s).deriv⟩⟩
    rw [(hhas s).deriv]
    exact hhas s

/-! ## Section 3: Asymptotic Dominance Across All Tower Heights -/

theorem finset_sum_div {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp [div_eq_mul_inv, Finset.sum_mul]

theorem tendsto_finset_sum_zero_atTop {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → ℝ → ℝ) (hg : ∀ a ∈ s, Tendsto (g a) atTop (nhds 0)) :
    Tendsto (fun x => ∑ a ∈ s, g a x) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

theorem tendsto_pow_div_exp_atTop (m : ℕ) :
    Tendsto (fun s : ℝ => s ^ m / Real.exp s) atTop (nhds 0) := by
  refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).congr fun s => ?_
  rw [Real.exp_neg, div_eq_mul_inv]

theorem tendsto_poly_div_exp_atTop (P : Polynomial ℝ) :
    Tendsto (fun s : ℝ => P.eval s / Real.exp s) atTop (nhds 0) := by
  have hsum : Tendsto (fun s : ℝ =>
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (s ^ i / Real.exp s)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun i _ => ?_
    simpa using (tendsto_pow_div_exp_atTop i).const_mul (P.coeff i)
  refine hsum.congr fun s => ?_
  rw [Polynomial.eval_eq_sum_range, finset_sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem tendsto_poly_mul_exp_pow_div_exp_pow_atTop (P : Polynomial ℝ) {a b : ℕ} (hab : a < b) :
    Tendsto (fun s : ℝ => P.eval s * (Real.exp s) ^ a / (Real.exp s) ^ b) atTop (nhds 0) := by
  have hdom : Tendsto (fun s : ℝ => ‖P.eval s / Real.exp s‖) atTop (nhds 0) :=
    (tendsto_poly_div_exp_atTop P).norm
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hexp_ge_one : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hpow_le : Real.exp s * (Real.exp s) ^ a ≤ (Real.exp s) ^ b := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hexp_ge_one hab
  rw [norm_div, norm_mul, norm_div, Real.norm_of_nonneg (pow_nonneg hexp_pos.le a),
    Real.norm_of_nonneg (pow_nonneg hexp_pos.le b), Real.norm_of_nonneg hexp_pos.le]
  calc ‖P.eval s‖ * (Real.exp s) ^ a / (Real.exp s) ^ b
      ≤ ‖P.eval s‖ * (Real.exp s) ^ a / (Real.exp s * (Real.exp s) ^ a) :=
        div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (pow_nonneg hexp_pos.le a))
          (mul_pos hexp_pos (pow_pos hexp_pos a)) hpow_le
    _ = ‖P.eval s‖ / Real.exp s :=
        mul_div_mul_right _ _ (pow_pos hexp_pos a).ne'

theorem poly_eq_zero_of_tendsto_zero (P : Polynomial ℝ)
    (hP : Tendsto (fun s : ℝ => P.eval s) atTop (nhds 0)) : P = 0 := by
  let d := P.natDegree
  have hlhs : Tendsto (fun s : ℝ => P.eval s / s ^ d) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hP.norm
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hpow_ge : 1 ≤ s ^ d := one_le_pow₀ hs
    rw [norm_div, Real.norm_of_nonneg (pow_nonneg hs_pos.le d)]
    exact div_le_self (norm_nonneg _) hpow_ge
  have hlow : Tendsto (fun s : ℝ =>
      ∑ i ∈ Finset.range d, P.coeff i * (s ^ i / s ^ d)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun i hi => ?_
    have hid : i + 1 ≤ d := Finset.mem_range.mp hi
    have hpow0 : Tendsto (fun s : ℝ => s ^ i / s ^ d) atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        have hs0 : 0 ≤ s := le_trans zero_le_one hs
        exact div_nonneg (pow_nonneg hs0 i) (pow_nonneg hs0 d)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
        have hle : s * s ^ i ≤ s ^ d := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hs hid
        calc s ^ i / s ^ d
            ≤ s ^ i / (s * s ^ i) :=
              div_le_div_of_nonneg_left (pow_nonneg hs_pos.le i)
                (mul_pos hs_pos (pow_pos hs_pos i)) hle
          _ = s⁻¹ := by
              have hne : s ^ i ≠ 0 := (pow_pos hs_pos i).ne'
              field_simp [hne, hs_pos.ne']
    simpa using hpow0.const_mul (P.coeff i)
  have hsub : Tendsto (fun s : ℝ =>
      P.eval s / s ^ d - ∑ i ∈ Finset.range d, P.coeff i * (s ^ i / s ^ d)) atTop (nhds 0) := by
    simpa using hlhs.sub hlow
  have hconst : Tendsto (fun _ : ℝ => P.leadingCoeff) atTop (nhds 0) := by
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hsd_ne : s ^ d ≠ 0 := (pow_pos hs_pos d).ne'
    have heval : P.eval s = (∑ i ∈ Finset.range d, P.coeff i * s ^ i) + P.leadingCoeff * s ^ d := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
    rw [heval, add_div, mul_div_cancel_right₀ _ hsd_ne, finset_sum_div]
    have hsum_eq : (∑ i ∈ Finset.range d, P.coeff i * s ^ i / s ^ d) =
        ∑ i ∈ Finset.range d, P.coeff i * (s ^ i / s ^ d) := by
      refine Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [hsum_eq, add_sub_cancel_left]
  have hlc : P.leadingCoeff = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact Polynomial.leadingCoeff_eq_zero.mp hlc

/-- Uniform tower growth inequality: for every `k, m : ℕ` and `s ≥ m + 1`,
`towerGen (k + 1) s * (towerGen (k + 1) s) ^ m ≤ towerGen (k + 2) s`. -/
theorem towerGen_succ_pow_le_towerGen_succ_succ (k m : ℕ) {s : ℝ}
    (hs : ((m + 1 : ℕ) : ℝ) ≤ s) :
    towerGen (k + 1) s * (towerGen (k + 1) s) ^ m ≤ towerGen (k + 2) s := by
  have hm1_pos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hs1 : 1 ≤ s := le_trans hm1_pos hs
  have hs0 : 0 ≤ s := le_trans zero_le_one hs1
  have hu1 : 1 ≤ towerGen k s := one_le_towerGen k hs0
  have hu0 : 0 ≤ towerGen k s := le_trans zero_le_one hu1
  have hsm : (m : ℝ) ≤ s - 1 := by
    have hs' : (m : ℝ) + 1 ≤ s := by simpa [Nat.cast_add, Nat.cast_one] using hs
    linarith
  have hm_prod : (m : ℝ) ≤ (s - 1) * towerGen k s :=
    le_trans hsm (le_mul_of_one_le_right (sub_nonneg.mpr hs1) hu1)
  have hm1_exp : ((m + 1 : ℕ) : ℝ) ≤ Real.exp ((s - 1) * towerGen k s) := by
    have hadd : ((m + 1 : ℕ) : ℝ) ≤ (s - 1) * towerGen k s + 1 := by
      push_cast
      linarith
    exact le_trans hadd (Real.add_one_le_exp _)
  have hu_exp : towerGen k s ≤ Real.exp (towerGen k s) :=
    le_trans (by linarith) (Real.add_one_le_exp (towerGen k s))
  have hprod_le : ((m + 1 : ℕ) : ℝ) * towerGen k s ≤ towerGen (k + 1) s := by
    calc ((m + 1 : ℕ) : ℝ) * towerGen k s
        ≤ Real.exp ((s - 1) * towerGen k s) * Real.exp (towerGen k s) :=
          mul_le_mul hm1_exp hu_exp hu0 (Real.exp_pos _).le
      _ = Real.exp ((s - 1) * towerGen k s + towerGen k s) := (Real.exp_add _ _).symm
      _ = Real.exp (s * towerGen k s) := by ring_nf
      _ = towerGen (k + 1) s := (towerGen_succ k s).symm
  rw [← pow_succ', towerGen_succ, ← Real.exp_nat_mul, towerGen_succ]
  apply Real.exp_le_exp.mpr
  calc ((m + 1 : ℕ) : ℝ) * (s * towerGen k s)
      = s * (((m + 1 : ℕ) : ℝ) * towerGen k s) := by ring
    _ ≤ s * towerGen (k + 1) s := mul_le_mul_of_nonneg_left hprod_le hs0

/-- Inductive exponential-tower dominance: for every `k : ℕ`, every `g` in `IsTowerPoly k`,
and all `a < b`, `g(s) * (towerGen (k + 1) s)^a / (towerGen (k + 1) s)^b → 0` as `s → +∞`. -/
theorem IsTowerPoly.tendsto_mul_towerGen_pow_div_towerGen_pow_atTop :
    ∀ {k : ℕ} {g : ℝ → ℝ}, IsTowerPoly k g →
      ∀ {a b : ℕ}, a < b →
        Tendsto (fun s : ℝ => g s * (towerGen (k + 1) s) ^ a / (towerGen (k + 1) s) ^ b)
          atTop (nhds 0)
  | 0, g, ⟨P, hP⟩, a, b, hab => by
    refine (tendsto_poly_mul_exp_pow_div_exp_pow_atTop P hab).congr fun s => ?_
    rw [hP s, towerGen_succ, towerGen_zero, mul_one]
  | k + 1, g, ⟨M, A, hA, hg_eq⟩, a, b, hab => by
    have hsum : Tendsto (fun s : ℝ =>
        ∑ m ∈ Finset.range M,
          A m s * (towerGen (k + 1) s) ^ m * (towerGen (k + 2) s) ^ a / (towerGen (k + 2) s) ^ b)
        atTop (nhds 0) := by
      refine tendsto_finset_sum_zero_atTop _ _ fun m _ => ?_
      have hih : Tendsto (fun s : ℝ => A m s / towerGen (k + 1) s) atTop (nhds 0) := by
        simpa using IsTowerPoly.tendsto_mul_towerGen_pow_div_towerGen_pow_atTop
          (hA m) (a := 0) (b := 1) Nat.zero_lt_one
      have hdom : Tendsto (fun s : ℝ => ‖A m s / towerGen (k + 1) s‖) atTop (nhds 0) := hih.norm
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop ((m + 1 : ℕ) : ℝ)] with s hs
      have hm1_pos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hs0 : 0 ≤ s := le_trans (by positivity) (le_trans hm1_pos hs)
      have htk1_pos : 0 < towerGen (k + 1) s := towerGen_pos (k + 1) s
      have htk2_pos : 0 < towerGen (k + 2) s := towerGen_pos (k + 2) s
      have htk2_ge_one : 1 ≤ towerGen (k + 2) s := one_le_towerGen (k + 2) hs0
      have hpow_le : towerGen (k + 1) s * (towerGen (k + 1) s) ^ m ≤ towerGen (k + 2) s :=
        towerGen_succ_pow_le_towerGen_succ_succ k m hs
      have hden_le :
          towerGen (k + 1) s * ((towerGen (k + 1) s) ^ m * (towerGen (k + 2) s) ^ a) ≤
            (towerGen (k + 2) s) ^ b := by
        calc towerGen (k + 1) s * ((towerGen (k + 1) s) ^ m * (towerGen (k + 2) s) ^ a)
            = (towerGen (k + 1) s * (towerGen (k + 1) s) ^ m) * (towerGen (k + 2) s) ^ a := by
              ring
          _ ≤ towerGen (k + 2) s * (towerGen (k + 2) s) ^ a :=
              mul_le_mul_of_nonneg_right hpow_le (pow_nonneg htk2_pos.le a)
          _ = (towerGen (k + 2) s) ^ (a + 1) := (pow_succ' _ a).symm
          _ ≤ (towerGen (k + 2) s) ^ b := pow_le_pow_right₀ htk2_ge_one hab
      have hnum_pos : 0 < (towerGen (k + 1) s) ^ m * (towerGen (k + 2) s) ^ a :=
        mul_pos (pow_pos htk1_pos m) (pow_pos htk2_pos a)
      rw [mul_assoc, norm_div, norm_mul, norm_div,
        Real.norm_of_nonneg hnum_pos.le,
        Real.norm_of_nonneg (pow_nonneg htk2_pos.le b),
        Real.norm_of_nonneg htk1_pos.le]
      calc ‖A m s‖ * ((towerGen (k + 1) s) ^ m * (towerGen (k + 2) s) ^ a) /
              (towerGen (k + 2) s) ^ b
          ≤ ‖A m s‖ * ((towerGen (k + 1) s) ^ m * (towerGen (k + 2) s) ^ a) /
              (towerGen (k + 1) s * ((towerGen (k + 1) s) ^ m * (towerGen (k + 2) s) ^ a)) :=
            div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hnum_pos.le)
              (mul_pos htk1_pos hnum_pos) hden_le
        _ = ‖A m s‖ / towerGen (k + 1) s :=
            mul_div_mul_right _ _ hnum_pos.ne'
    refine hsum.congr fun s => ?_
    rw [hg_eq s, Finset.sum_mul, finset_sum_div]

theorem IsTowerPoly.tendsto_div_towerGen_succ_atTop {k : ℕ} {g : ℝ → ℝ} (hg : IsTowerPoly k g) :
    Tendsto (fun s : ℝ => g s / towerGen (k + 1) s) atTop (nhds 0) := by
  simpa using hg.tendsto_mul_towerGen_pow_div_towerGen_pow_atTop (a := 0) (b := 1) Nat.zero_lt_one

/-! ## Section 4: All-Height Jet Expansion & Leading-Term Decomposition (`h = k + 2 ≥ 2`) -/

/-- Reindexing identity for one step of a triangular derivative recurrence. -/
theorem sum_range_step_reindex (n : ℕ) (a b c : ℕ → ℝ) (ha_zero : a (n + 1) = 0)
    (hc0 : a 0 = c 0) (hck : ∀ k, a (k + 1) + b k = c (k + 1)) :
    ∑ k ∈ Finset.range (n + 1), (a k + b k) = ∑ k ∈ Finset.range (n + 2), c k := by
  have ha_ext : ∑ k ∈ Finset.range (n + 1), a k = a 0 + ∑ k ∈ Finset.range (n + 1), a (k + 1) := by
    calc ∑ k ∈ Finset.range (n + 1), a k
        = ∑ k ∈ Finset.range (n + 1), a k + a (n + 1) := by rw [ha_zero, add_zero]
      _ = ∑ k ∈ Finset.range (n + 2), a k := (Finset.sum_range_succ a (n + 1)).symm
      _ = (∑ k ∈ Finset.range (n + 1), a (k + 1)) + a 0 := Finset.sum_range_succ' a (n + 1)
      _ = a 0 + ∑ k ∈ Finset.range (n + 1), a (k + 1) := add_comm _ _
  rw [Finset.sum_add_distrib, ha_ext, add_assoc, ← Finset.sum_add_distrib,
    Finset.sum_range_succ' c (n + 1), add_comm (∑ k ∈ Finset.range (n + 1), c (k + 1)) (c 0), hc0]
  congr 1
  exact Finset.sum_congr rfl fun k _ => hck k

/-- Recursive jet coefficient functions `towerJetCoeff k n m : ℝ → ℝ` (`0 ≤ m ≤ n`) such that
`iteratedDeriv n (towerGen (k + 2)) s = ∑_{m=0}^n towerJetCoeff k n m s * (towerGen (k + 1) s)^m * towerGen (k + 2) s`. -/
noncomputable def towerJetCoeff (k : ℕ) : ℕ → ℕ → (ℝ → ℝ)
  | 0, 0 => fun _ => 1
  | 0, _ + 1 => fun _ => 0
  | n + 1, 0 => deriv (towerJetCoeff k n 0)
  | n + 1, m + 1 => fun s =>
      deriv (towerJetCoeff k n (m + 1)) s +
        ((m + 1 : ℕ) : ℝ) * L k s * towerGen k s * towerJetCoeff k n (m + 1) s +
        L (k + 1) s * towerJetCoeff k n m s

/-- `towerJetCoeff k n m = 0` whenever `n < m`. -/
theorem towerJetCoeff_eq_zero_of_gt (k : ℕ) :
    ∀ (n m : ℕ), n < m → towerJetCoeff k n m = fun _ => 0
  | 0, 0, h => (lt_irrefl 0 h).elim
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => (Nat.not_lt_zero (n + 1) h).elim
  | n + 1, m + 1, h => by
    have hnm : n < m := Nat.lt_of_succ_lt_succ h
    have hnm1 : n < m + 1 := Nat.lt_trans hnm (Nat.lt_succ_self m)
    funext s
    simp [towerJetCoeff, towerJetCoeff_eq_zero_of_gt k n (m + 1) hnm1,
      towerJetCoeff_eq_zero_of_gt k n m hnm]

/-- On the diagonal `m = n`, `towerJetCoeff k n n s = (L (k + 1) s) ^ n`. -/
theorem towerJetCoeff_diag (k : ℕ) :
    ∀ (n : ℕ) (s : ℝ), towerJetCoeff k n n s = (L (k + 1) s) ^ n
  | 0, _ => rfl
  | n + 1, s => by
    have hgt : towerJetCoeff k n (n + 1) = fun _ => 0 :=
      towerJetCoeff_eq_zero_of_gt k n (n + 1) (Nat.lt_succ_self n)
    simp [towerJetCoeff, hgt, towerJetCoeff_diag k n s, pow_succ']

/-- Every jet coefficient `towerJetCoeff k n m` belongs to `IsTowerPoly k`. -/
theorem isTowerPoly_towerJetCoeff (k : ℕ) :
    ∀ (n m : ℕ), IsTowerPoly k (towerJetCoeff k n m)
  | 0, 0 => IsTowerPoly.const k 1
  | 0, _ + 1 => IsTowerPoly.zero k
  | n + 1, 0 => (isTowerPoly_towerJetCoeff k n 0).hasDerivAt_and_deriv.2
  | n + 1, m + 1 => by
    have ih1 := isTowerPoly_towerJetCoeff k n (m + 1)
    have ih0 := isTowerPoly_towerJetCoeff k n m
    have hterm1 : IsTowerPoly k (deriv (towerJetCoeff k n (m + 1))) :=
      ih1.hasDerivAt_and_deriv.2
    have hterm2 : IsTowerPoly k (fun s =>
        ((m + 1 : ℕ) : ℝ) * L k s * towerGen k s * towerJetCoeff k n (m + 1) s) := by
      have h1 := (IsTowerPoly.const k ((m + 1 : ℕ) : ℝ)).mul (IsTowerPoly.L_mem k)
      have h2 := h1.mul (IsTowerPoly.towerGen_mem k)
      exact (h2.mul ih1).congr fun s => by ring
    have hterm3 : IsTowerPoly k (fun s => L (k + 1) s * towerJetCoeff k n m s) :=
      (IsTowerPoly.L_succ_mem k).mul ih0
    exact ((hterm1.add hterm2).add hterm3).congr fun s => by
      dsimp [towerJetCoeff]

theorem hasDerivAt_towerJetCoeff (k n m : ℕ) (s : ℝ) :
    HasDerivAt (towerJetCoeff k n m) (deriv (towerJetCoeff k n m) s) s :=
  (isTowerPoly_towerJetCoeff k n m).hasDerivAt_and_deriv.1 s

theorem hasDerivAt_towerJetCoeff_term (k n m : ℕ) (s : ℝ) :
    HasDerivAt (fun w : ℝ => towerJetCoeff k n m w * (towerGen (k + 1) w) ^ m * towerGen (k + 2) w)
      (((deriv (towerJetCoeff k n m) s +
            (m : ℝ) * L k s * towerGen k s * towerJetCoeff k n m s) *
          (towerGen (k + 1) s) ^ m +
        (L (k + 1) s * towerJetCoeff k n m s) * (towerGen (k + 1) s) ^ (m + 1)) *
          towerGen (k + 2) s) s := by
  have h1 :=
    ((hasDerivAt_towerJetCoeff k n m s).mul (hasDerivAt_towerGen_succ_pow k m s)).mul
      (hasDerivAt_towerGen_succ (k + 1) s)
  convert h1 using 1
  dsimp only [Pi.mul_apply]
  rw [pow_succ]
  ring

/-- Exact jet expansion of the `n`-th derivative of `towerGen (k + 2)` for every `k, n : ℕ`. -/
theorem iteratedDeriv_towerGen_succ_succ_eq_sum (k n : ℕ) :
    iteratedDeriv n (towerGen (k + 2)) = fun s : ℝ =>
      ∑ m ∈ Finset.range (n + 1),
        towerJetCoeff k n m s * (towerGen (k + 1) s) ^ m * towerGen (k + 2) s := by
  induction n with
  | zero =>
    funext s
    simp [iteratedDeriv_zero, towerJetCoeff]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have hsum : HasDerivAt
        (fun w : ℝ => ∑ m ∈ Finset.range (n + 1),
          towerJetCoeff k n m w * (towerGen (k + 1) w) ^ m * towerGen (k + 2) w)
        (∑ m ∈ Finset.range (n + 1),
          (((deriv (towerJetCoeff k n m) s +
                (m : ℝ) * L k s * towerGen k s * towerJetCoeff k n m s) *
              (towerGen (k + 1) s) ^ m +
            (L (k + 1) s * towerJetCoeff k n m s) * (towerGen (k + 1) s) ^ (m + 1)) *
              towerGen (k + 2) s)) s :=
      HasDerivAt.fun_sum fun m _ => hasDerivAt_towerJetCoeff_term k n m s
    rw [hsum.deriv]
    let a : ℕ → ℝ := fun m =>
      (deriv (towerJetCoeff k n m) s +
          (m : ℝ) * L k s * towerGen k s * towerJetCoeff k n m s) *
        (towerGen (k + 1) s) ^ m * towerGen (k + 2) s
    let b : ℕ → ℝ := fun m =>
      (L (k + 1) s * towerJetCoeff k n m s) * (towerGen (k + 1) s) ^ (m + 1) * towerGen (k + 2) s
    have hsplit : (∑ m ∈ Finset.range (n + 1),
        (((deriv (towerJetCoeff k n m) s +
              (m : ℝ) * L k s * towerGen k s * towerJetCoeff k n m s) *
            (towerGen (k + 1) s) ^ m +
          (L (k + 1) s * towerJetCoeff k n m s) * (towerGen (k + 1) s) ^ (m + 1)) *
            towerGen (k + 2) s)) =
        ∑ m ∈ Finset.range (n + 1), (a m + b m) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [a, b]
      ring
    have ha_zero : a (n + 1) = 0 := by
      dsimp [a]
      rw [towerJetCoeff_eq_zero_of_gt k n (n + 1) (Nat.lt_succ_self n)]
      simp
    rw [hsplit]
    refine sum_range_step_reindex n a b
      (fun m => towerJetCoeff k (n + 1) m s * (towerGen (k + 1) s) ^ m * towerGen (k + 2) s)
      ha_zero ?_ (fun m => ?_)
    · dsimp [a, towerJetCoeff]
      simp
    · dsimp [a, b, towerJetCoeff]
      ring

/-- Every logarithmic derivative `iteratedDeriv n (towerGen (k + 2)) / towerGen (k + 2)` belongs
to `IsTowerPoly (k + 1)`. -/
theorem isTowerPoly_iteratedDeriv_towerGen_div (k n : ℕ) :
    IsTowerPoly (k + 1) (fun s => iteratedDeriv n (towerGen (k + 2)) s / towerGen (k + 2) s) := by
  refine ⟨n + 1, towerJetCoeff k n, isTowerPoly_towerJetCoeff k n, fun s => ?_⟩
  dsimp only
  rw [congrFun (iteratedDeriv_towerGen_succ_succ_eq_sum k n) s, ← Finset.sum_mul,
    mul_div_cancel_right₀ _ (towerGen_ne_zero (k + 2) s)]

/-- **Leading-Term Jet Decomposition for `towerGen (k + 2)`:**
For every `k, n : ℕ`, `iteratedDeriv n (towerGen (k + 2)) s` decomposes as the leading term
`(L (k + 1) s)^n * (towerGen (k + 1) s)^n * towerGen (k + 2) s` plus lower powers
`(towerGen (k + 1) s)^m` (`m < n`) with `IsTowerPoly k` coefficients. -/
theorem iteratedDeriv_towerGen_succ_succ_eq_lead_add_lower (k n : ℕ) (s : ℝ) :
    iteratedDeriv n (towerGen (k + 2)) s =
      ((L (k + 1) s) ^ n * (towerGen (k + 1) s) ^ n +
        ∑ m ∈ Finset.range n, towerJetCoeff k n m s * (towerGen (k + 1) s) ^ m) *
        towerGen (k + 2) s := by
  rw [congrFun (iteratedDeriv_towerGen_succ_succ_eq_sum k n) s, Finset.sum_range_succ,
    towerJetCoeff_diag, ← Finset.sum_mul]
  ring

theorem iteratedDeriv_towerGen_leading_decomp (k n : ℕ) :
    ∃ B : ℕ → (ℝ → ℝ), (∀ m, IsTowerPoly k (B m)) ∧ ∀ s : ℝ,
      iteratedDeriv n (towerGen (k + 2)) s =
        ((L (k + 1) s) ^ n * (towerGen (k + 1) s) ^ n +
          ∑ m ∈ Finset.range n, B m s * (towerGen (k + 1) s) ^ m) *
          towerGen (k + 2) s :=
  ⟨towerJetCoeff k n, isTowerPoly_towerJetCoeff k n,
    iteratedDeriv_towerGen_succ_succ_eq_lead_add_lower k n⟩

/-! ## Section 5: All-Height Non-Holonomicity (`h ≥ 2`) & Exact Phase Transition (`h ≤ 1`) -/

/-- For `n < r`, `Q(s) * (towerGen (k + 2))^{(n)}(s) / ((towerGen (k + 1) s)^r * towerGen (k + 2) s) → 0`
as `s → +∞`. -/
theorem tendsto_poly_mul_iteratedDeriv_towerGen_div_of_lt (k : ℕ) (Q : Polynomial ℝ)
    {n r : ℕ} (hnr : n < r) :
    Tendsto (fun s : ℝ =>
        Q.eval s * iteratedDeriv n (towerGen (k + 2)) s /
          ((towerGen (k + 1) s) ^ r * towerGen (k + 2) s))
      atTop (nhds 0) := by
  have hsum : Tendsto (fun s : ℝ =>
      ∑ m ∈ Finset.range (n + 1),
        (Q.eval s * towerJetCoeff k n m s) * (towerGen (k + 1) s) ^ m /
          (towerGen (k + 1) s) ^ r) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun m hm => ?_
    have hmr : m < r := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hnr
    exact ((isTowerPoly_towerJetCoeff k n m).poly_mul Q).tendsto_mul_towerGen_pow_div_towerGen_pow_atTop hmr
  refine hsum.congr fun s => ?_
  rw [congrFun (iteratedDeriv_towerGen_succ_succ_eq_sum k n) s, ← Finset.sum_mul, ← mul_assoc,
    mul_div_mul_right _ _ (towerGen_ne_zero (k + 2) s), Finset.mul_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Subtracting the leading term `Q(s) * (L (k + 1) s)^r` from
`Q(s) * (towerGen (k + 2))^{(r)}(s) / ((towerGen (k + 1) s)^r * towerGen (k + 2) s)` leaves
lower-order terms tending to `0` as `s → +∞`. -/
theorem tendsto_poly_mul_iteratedDeriv_towerGen_sub_lead_div (k : ℕ) (Q : Polynomial ℝ) (r : ℕ) :
    Tendsto (fun s : ℝ =>
      Q.eval s * iteratedDeriv r (towerGen (k + 2)) s /
          ((towerGen (k + 1) s) ^ r * towerGen (k + 2) s) -
        Q.eval s * (L (k + 1) s) ^ r) atTop (nhds 0) := by
  have hsum : Tendsto (fun s : ℝ =>
      ∑ m ∈ Finset.range r,
        (Q.eval s * towerJetCoeff k r m s) * (towerGen (k + 1) s) ^ m /
          (towerGen (k + 1) s) ^ r) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun m hm => ?_
    exact ((isTowerPoly_towerJetCoeff k r m).poly_mul Q).tendsto_mul_towerGen_pow_div_towerGen_pow_atTop
      (Finset.mem_range.mp hm)
  refine hsum.congr fun s => ?_
  have htk1_ne : (towerGen (k + 1) s) ^ r ≠ 0 := (pow_pos (towerGen_pos (k + 1) s) r).ne'
  rw [iteratedDeriv_towerGen_succ_succ_eq_lead_add_lower k r s, ← mul_assoc,
    mul_div_mul_right _ _ (towerGen_ne_zero (k + 2) s), mul_add, add_div,
    ← mul_assoc, mul_div_cancel_right₀ _ htk1_ne, add_sub_cancel_left,
    Finset.mul_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- For every `k, r : ℕ` and polynomial `Q : Polynomial ℝ`,
`Q(s) / ((towerGen (k + 1) s)^r * towerGen (k + 2) s) → 0` as `s → +∞`. -/
theorem tendsto_poly_div_towerGen_pow_mul_towerGen_atTop (k : ℕ) (Q : Polynomial ℝ) (r : ℕ) :
    Tendsto (fun s : ℝ => Q.eval s / ((towerGen (k + 1) s) ^ r * towerGen (k + 2) s))
      atTop (nhds 0) := by
  have hdom : Tendsto (fun s : ℝ => ‖Q.eval s / Real.exp s‖) atTop (nhds 0) :=
    (tendsto_poly_div_exp_atTop Q).norm
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have htk1_ge_one : 1 ≤ towerGen (k + 1) s := one_le_towerGen (k + 1) hs
  have htk1_pow_ge_one : 1 ≤ (towerGen (k + 1) s) ^ r := one_le_pow₀ htk1_ge_one
  have hexp_le_tk2 : Real.exp s ≤ towerGen (k + 2) s := exp_le_towerGen_succ (k + 1) hs
  have hexp_le_den : Real.exp s ≤ (towerGen (k + 1) s) ^ r * towerGen (k + 2) s :=
    le_trans hexp_le_tk2 (le_mul_of_one_le_left (towerGen_pos (k + 2) s).le htk1_pow_ge_one)
  have hden_pos : 0 < (towerGen (k + 1) s) ^ r * towerGen (k + 2) s :=
    mul_pos (pow_pos (towerGen_pos (k + 1) s) r) (towerGen_pos (k + 2) s)
  rw [norm_div, norm_div, Real.norm_of_nonneg hden_pos.le, Real.norm_of_nonneg hexp_pos.le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hexp_pos hexp_le_den

/-- In any inhomogeneous linear ODE `∑_{j=0}^r P_j(s) (towerGen (k + 2))^{(j)}(s) = Q(s)` with
polynomial coefficients, the highest-order coefficient `P (Fin.last r)` vanishes identically. -/
theorem last_coeff_eq_zero_of_towerGen_inhom_ode (k r : ℕ)
    (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ)
    (hode : ∀ s : ℝ,
      ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) (towerGen (k + 2)) s = Q.eval s) :
    P (Fin.last r) = 0 := by
  have hlow_sum : Tendsto (fun s : ℝ =>
      ∑ j : Fin r, (P j.castSucc).eval s * iteratedDeriv (j : ℕ) (towerGen (k + 2)) s /
        ((towerGen (k + 1) s) ^ r * towerGen (k + 2) s)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun j _ => ?_
    exact tendsto_poly_mul_iteratedDeriv_towerGen_div_of_lt k (P j.castSucc) j.2
  have hlast_rem := tendsto_poly_mul_iteratedDeriv_towerGen_sub_lead_div k (P (Fin.last r)) r
  have hQ_tend := tendsto_poly_div_towerGen_pow_mul_towerGen_atTop k Q r
  have hcomb : Tendsto (fun s : ℝ =>
      (∑ j : Fin r, (P j.castSucc).eval s * iteratedDeriv (j : ℕ) (towerGen (k + 2)) s /
        ((towerGen (k + 1) s) ^ r * towerGen (k + 2) s)) +
      ((P (Fin.last r)).eval s * iteratedDeriv r (towerGen (k + 2)) s /
          ((towerGen (k + 1) s) ^ r * towerGen (k + 2) s) -
        (P (Fin.last r)).eval s * (L (k + 1) s) ^ r) -
      Q.eval s / ((towerGen (k + 1) s) ^ r * towerGen (k + 2) s)) atTop (nhds 0) := by
    simpa using (hlow_sum.add hlast_rem).sub hQ_tend
  have hlead_tend : Tendsto (fun s : ℝ => (P (Fin.last r)).eval s * (L (k + 1) s) ^ r)
      atTop (nhds 0) := by
    have hneg := hcomb.neg
    rw [neg_zero] at hneg
    refine hneg.congr fun s => ?_
    have htot : (∑ j : Fin r, (P j.castSucc).eval s * iteratedDeriv (j : ℕ) (towerGen (k + 2)) s /
          ((towerGen (k + 1) s) ^ r * towerGen (k + 2) s)) +
        (P (Fin.last r)).eval s * iteratedDeriv r (towerGen (k + 2)) s /
          ((towerGen (k + 1) s) ^ r * towerGen (k + 2) s) =
        Q.eval s / ((towerGen (k + 1) s) ^ r * towerGen (k + 2) s) := by
      rw [← finset_sum_div, ← add_div]
      have hsplit := Fin.sum_univ_castSucc
        (fun j : Fin (r + 1) => (P j).eval s * iteratedDeriv (j : ℕ) (towerGen (k + 2)) s)
      simp only [Fin.val_castSucc, Fin.val_last] at hsplit
      rw [← hsplit, hode s]
    linarith
  have hP_tend : Tendsto (fun s : ℝ => (P (Fin.last r)).eval s) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hlead_tend.norm
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hL : 1 ≤ (L (k + 1) s) ^ r := one_le_pow₀ (one_le_L (k + 1) hs)
    have hL0 : 0 ≤ (L (k + 1) s) ^ r := le_trans zero_le_one hL
    rw [norm_mul, Real.norm_of_nonneg hL0]
    exact le_mul_of_one_le_right (norm_nonneg _) hL
  exact poly_eq_zero_of_tendsto_zero (P (Fin.last r)) hP_tend

/-- Unconditional inhomogeneous non-holonomicity for `towerGen (k + 2)`. -/
theorem not_holonomic_towerGen_inhom_succ_succ (k r : ℕ)
    (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ)
    (hode : ∀ s : ℝ,
      ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) (towerGen (k + 2)) s = Q.eval s) :
    (∀ j : Fin (r + 1), P j = 0) ∧ Q = 0 := by
  have hP : ∀ j : Fin (r + 1), P j = 0 := by
    induction r with
    | zero =>
      intro j
      have hj : j = Fin.last 0 := Fin.ext (by omega)
      rw [hj]
      exact last_coeff_eq_zero_of_towerGen_inhom_ode k 0 P Q hode
    | succ r ih =>
      have hlast : P (Fin.last (r + 1)) = 0 :=
        last_coeff_eq_zero_of_towerGen_inhom_ode k (r + 1) P Q hode
      have hode' : ∀ s : ℝ,
          ∑ j : Fin (r + 1), (P j.castSucc).eval s * iteratedDeriv (j : ℕ) (towerGen (k + 2)) s =
            Q.eval s := by
        intro s
        have hsplit := hode s
        rw [Fin.sum_univ_castSucc] at hsplit
        simp only [Fin.val_castSucc, hlast, Polynomial.eval_zero, zero_mul, add_zero] at hsplit
        exact hsplit
      have hprev := ih (fun j => P j.castSucc) hode'
      intro j
      refine Fin.lastCases hlast hprev j
  refine ⟨hP, ?_⟩
  have hQ_zero : ∀ s : ℝ, Q.eval s = 0 := by
    intro s
    have h := hode s
    simp [hP] at h
    exact h.symm
  exact poly_eq_zero_of_tendsto_zero Q
    (tendsto_const_nhds.congr' (Eventually.of_forall fun s => (hQ_zero s).symm))

/-- **Unconditional All-Height Inhomogeneous Non-Holonomicity (`h ≥ 2`):**
For every height `h ≥ 2`, every differential order `r : ℕ`, and all polynomials
`P_0, ..., P_r, Q ∈ ℝ[X]`, if `∑_{j=0}^r P_j(s) (towerGen h)^{(j)}(s) = Q(s)` for all `s : ℝ`,
then `∀ j, P_j = 0` and `Q = 0`. -/
theorem not_holonomic_towerGen_inhom_all_heights :
    ∀ h ≥ 2, ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ),
      (∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) (towerGen h) s = Q.eval s) →
        (∀ j : Fin (r + 1), P j = 0) ∧ Q = 0 := by
  intro h hh r P Q hode
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  exact not_holonomic_towerGen_inhom_succ_succ k r P Q hode

/-- **Unconditional All-Height Homogeneous Non-Holonomicity (`h ≥ 2`):**
For every height `h ≥ 2`, every differential order `r : ℕ`, and every polynomial tuple
`P : Fin (r + 1) → Polynomial ℝ`, any linear ODE `∑_{j=0}^r P_j(s) (towerGen h)^{(j)}(s) = 0`
must have `P_j = 0` for all `j : Fin (r + 1)`. -/
theorem not_holonomic_towerGen_all_heights :
    ∀ h ≥ 2, ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ),
      (∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) (towerGen h) s = 0) →
        ∀ j : Fin (r + 1), P j = 0 := by
  intro h hh r P hode
  exact (not_holonomic_towerGen_inhom_all_heights h hh r P 0 (by simpa using hode)).1

/-- Existential non-holonomicity statement for all heights `h ≥ 2`. -/
theorem no_nontrivial_linear_ode_towerGen_all_heights :
    ∀ h ≥ 2, ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ),
      (∃ j : Fin (r + 1), P j ≠ 0) →
        ∃ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) (towerGen h) s ≠ 0 := by
  intro h hh r P hne
  by_contra hall
  rcases hne with ⟨j, hj⟩
  exact hj (not_holonomic_towerGen_all_heights h hh r P
    (fun s => not_ne_iff.mp (fun h0 => hall ⟨s, h0⟩)) j)

/-- Specialization to base `π` across all heights `h ≥ 2`:
`towerGen h (Real.log Real.pi) = ^h π` and `towerGen h` is non-holonomic of all orders. -/
theorem tetration_pi_all_heights_generating_not_holonomic :
    ∀ h ≥ 2,
      towerGen h (Real.log Real.pi) = PiTower.tetration Real.pi h ∧
        ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ),
          (∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) (towerGen h) s = 0) →
            ∀ j : Fin (r + 1), P j = 0 :=
  fun h hh => ⟨towerGen_log_pi_eq_tetration h, not_holonomic_towerGen_all_heights h hh⟩

/-- A function `f : ℝ → ℝ` is holonomic ($D$-finite) over `ℝ[X]` if it satisfies a nontrivial
homogeneous linear ordinary differential equation with polynomial coefficients. -/
def IsHolonomic (f : ℝ → ℝ) : Prop :=
  ∃ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ), (∃ j : Fin (r + 1), P j ≠ 0) ∧
    ∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) f s = 0

/-- O3 Positive Control (`h = 0`): `towerGen 0 = 1` is holonomic (`(towerGen 0)' = 0`). -/
theorem isHolonomic_towerGen_zero : IsHolonomic (towerGen 0) := by
  refine ⟨1, ![0, 1], ⟨1, by simp⟩, fun s => ?_⟩
  rw [Fin.sum_univ_two]
  have h0 : towerGen 0 = fun _ => (1 : ℝ) := rfl
  simp [h0, iteratedDeriv_one]

/-- O3 Positive Control (`h = 1`): `towerGen 1 = Real.exp` is holonomic (`f' - f = 0`). -/
theorem isHolonomic_towerGen_one : IsHolonomic (towerGen 1) := by
  refine ⟨1, ![-1, 1], ⟨1, by simp⟩, fun s => ?_⟩
  rw [Fin.sum_univ_two, towerGen_one_eq_exp]
  simp [iteratedDeriv_zero, iteratedDeriv_one, Real.deriv_exp]

theorem not_isHolonomic_towerGen_of_two_le {h : ℕ} (hh : 2 ≤ h) :
    ¬ IsHolonomic (towerGen h) := by
  intro ⟨r, P, ⟨j, hj⟩, hode⟩
  exact hj (not_holonomic_towerGen_all_heights h hh r P hode j)

/-- **Exact Phase Transition Theorem (`holonomic_towerGen_iff`):**
For every tower height `h : ℕ`, `towerGen h` is holonomic if and only if `h ≤ 1`. -/
theorem holonomic_towerGen_iff : ∀ h : ℕ, IsHolonomic (towerGen h) ↔ h ≤ 1 := by
  intro h
  constructor
  · intro hhol
    by_contra hgt
    have hh : 2 ≤ h := by omega
    exact not_isHolonomic_towerGen_of_two_le hh hhol
  · intro hh
    by_cases h0 : h = 0
    · subst h0
      exact isHolonomic_towerGen_zero
    · have h1 : h = 1 := by omega
      subst h1
      exact isHolonomic_towerGen_one

end PiTower.Staging.W7A1AllHeightNonHolonomic
