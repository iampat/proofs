/-
Copyright (c) 2026 PiTower Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.FunctionalTowerAndModularDenom

/-!
# Round 8 Wave 7 (`w7_b3_all_height_real_tetration_algindep`): Unconditional All-Height Real Tetration Functional Algebraic Independence

Track B (`tet4_pi` / functional tower), Worker `W7-B3`.

Proves unconditionally in Lean 4 (zero `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only)
the complete functional algebraic independence of real tetration functions for **ALL heights `h : ℕ`** on
`Set.Ioi (1 : ℝ)`, on arbitrary unbounded subsets `S ⊆ Set.Ioi (1 : ℝ)`, and on discrete integer
sequences `ℕ` / `Set.Ici (2 : ℕ)`:

1. **Unified Super-Exponential Hierarchy (`Section 1`):**
   - `fullTetrationScale : ℕ → ℝ → ℝ`:
     `0 ↦ Real.log`, `1 ↦ id (= tetration · 1)`, `2 ↦ Real.exp`,
     `m + 3 ↦ (fun x => PiTower.tetration x (m + 2))` (`^2 x, ^3 x, ^4 x, ...`).
   - Proves super-polynomial dominance at every rung along `atTop : Filter ℝ`:
     `(log x)^M / x → 0`, `x^M / e^x → 0`, `(e^x)^M / x^x → 0`, and
     `(tetration x k)^M / tetration x (k + 1) → 0` for all `k ≥ 2` and `M : ℕ`.

2. **General Growth-Chain Elimination & Unbounded-Domain Master Theorem (`Section 2`):**
   - `IsSuperPolyGrowthChain` and `mvPoly_eq_zero_of_growth_chain_seq` for arbitrary growth chains
     along any sequence `a_n → +∞`.
   - `algIndep_growth_chain_of_unbounded` & `algIndep_fullTetrationScale_of_unbounded` (over both `ℂ` and `ℝ`):
     for ANY type `X` and ANY map `φ : X → ℝ` unbounded above (`∀ B : ℝ, ∃ x : X, B ≤ φ x`), the
     composition `i ↦ fullTetrationScale i.1 ∘ φ` is algebraically independent for every prefix length `r : ℕ`.

3. **All-Height Real Tetration Functional Algebraic Independence on `(1, ∞)` (`Section 3`):**
   - `algIndep_real_tetration_tower_Ioi (h : ℕ)` & `algIndep_real_tetration_tower_Ioi_real (h : ℕ)`:
     unconditional algebraic independence over `ℂ` and over `ℝ` of the full `(h + 2)`-tuple
     `(log x, x, e^x, ^2 x, ..., ^h x)` on `Set.Ioi (1 : ℝ)` for ALL `h : ℕ`.
   - Explicit `Fin.cons` formulations for:
     - **Family C** (`h + 3` functions): `(log x, x, e^x, ^2 x, ..., ^(h+1) x)` (`algIndep_log_id_exp_tetration_Ioi`),
     - **Family B** (`h + 2` functions): `(log x, x, ^2 x, ..., ^(h+1) x)` (`algIndep_log_and_tetration_Ioi`),
     - **Family A** (`h + 1` functions): `(x, ^2 x, ..., ^(h+1) x)` (`algIndep_pure_tetration_Ioi`),
     over BOTH `ℂ` and `ℝ` on `Set.Ioi (1 : ℝ)` for ALL `h : ℕ`.
   - Exact transcendence degree `Algebra.trdeg ℂ = h + 2` (`trdeg_adjoin_real_tetration_tower_Ioi`)
     and top-rung transcendence `transcendental_tetration_over_lower_Ioi` /
     `transcendental_pure_tetration_succ_Ioi`.

4. **Unbounded Subsets `S ⊆ (1, ∞)`, Rays `(a, ∞)`, and Discrete `ℕ` Sequences (`Section 4`):**
   - Restrictions to any unbounded subset `S ⊆ Set.Ioi (1 : ℝ)` (`¬ BddAbove S`) and any ray `Set.Ioi a`.
   - Discrete `ℕ` sequence corollaries (`algIndep_nat_tetration_tower`, `algIndep_nat_id_exp_tetration`,
     `algIndep_nat_id_exp_tetration_Ici_two`, `algIndep_natTetration_seq_Ici_two`) proving that
     `n ↦ (n, e^n, ^2 n, ..., ^(h+1) n)` and exact integer tetration `n ↦ natTetration n k` are
     algebraically independent over `ℂ` and `ℝ` on `ℕ` and on `{n : ℕ | 2 ≤ n}`.

5. **Height `h = 4` Specializations & O3 Controls (`Section 5`):**
   - Explicit `h = 4` `6`-tuple `(log x, x, e^x, x^x, ^3 x, ^4 x)` on `Set.Ioi (1 : ℝ)`.
   - **O3 Control 1:** Adding `x^2` (`o3_not_algIndep_id_and_sq_Ioi`) or `exp(log x)`
     (`o3_not_algIndep_id_and_exp_log_Ioi`) breaks algebraic independence.
   - **O3 Control 2:** Algebraic independence collapses on every finite subset (`o3_not_algIndep_on_finite_set`),
     including `{(2 : ℝ)}` (`o3_not_algIndep_tetration_tower_on_singleton_two`,
     `o3_not_algIndep_rat_pure_tetration_on_singleton_two`), witnessing the functional-to-numerical
     specialization gap.
-/

namespace PiTower.Staging.W7B3AllHeightTetrationAlgIndep

open Filter Topology PiTower.FunctionalTowerAndModularDenom
open scoped Polynomial Cardinal

/-! ## Section 1: Unified Super-Exponential Scale Hierarchy & Rung Limits -/

/-- Unified countable super-exponential hierarchy on `ℝ`:
- `0 ↦ Real.log`
- `1 ↦ id` (`= tetration · 1`)
- `2 ↦ Real.exp`
- `m + 3 ↦ (fun x => PiTower.tetration x (m + 2))` (`x^x, ^3 x, ^4 x, ...`). -/
noncomputable def fullTetrationScale : ℕ → ℝ → ℝ
  | 0 => Real.log
  | 1 => fun x => x
  | 2 => Real.exp
  | m + 3 => fun x => PiTower.tetration x (m + 2)

@[simp]
theorem fullTetrationScale_zero (x : ℝ) : fullTetrationScale 0 x = Real.log x := rfl

@[simp]
theorem fullTetrationScale_one (x : ℝ) : fullTetrationScale 1 x = x := rfl

@[simp]
theorem fullTetrationScale_two (x : ℝ) : fullTetrationScale 2 x = Real.exp x := rfl

@[simp]
theorem fullTetrationScale_add_three (m : ℕ) (x : ℝ) :
    fullTetrationScale (m + 3) x = PiTower.tetration x (m + 2) := rfl

theorem fullTetrationScale_one_eq_tetration (x : ℝ) :
    fullTetrationScale 1 x = PiTower.tetration x 1 := by
  rw [fullTetrationScale_one, PiTower.tetration_one]

theorem fullTetrationScale_tetration {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    fullTetrationScale (k + 1) x = PiTower.tetration x k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 2 + m + 1 = m + 3 := by omega
  have h2 : 2 + m = m + 2 := by omega
  rw [h1, h2]
  rfl

/-- Rung `1 → 2`: for every `M : ℕ`, `x^M / Real.exp x → 0` as `x → +∞`. -/
theorem tendsto_id_pow_div_exp (M : ℕ) :
    Tendsto (fun x : ℝ => x ^ M / Real.exp x) atTop (nhds 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M
  refine h.congr fun x => ?_
  rw [Real.exp_neg, div_eq_mul_inv]

/-- Rung `2 → 3`: for every `M : ℕ`, `(Real.exp x)^M / PiTower.tetration x 2 → 0` as `x → +∞`. -/
theorem tendsto_exp_pow_div_tetration_two (M : ℕ) :
    Tendsto (fun x : ℝ => (Real.exp x) ^ M / PiTower.tetration x 2) atTop (nhds 0) := by
  have hexp_neg : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  refine squeeze_zero' ?_ ?_ hexp_neg
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_nonneg (pow_nonneg (Real.exp_pos x).le M)
      (PiTower.tetration_nonneg (by linarith) 2)
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop ((M : ℝ) + 1)] with x hx hlog
    rw [PiTower.tetration_exp_log (by linarith) 1, PiTower.tetration_one,
      ← Real.exp_nat_mul, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith

/-- Every rung `fullTetrationScale m` tends to `+∞` as `x → +∞`. -/
theorem fullTetrationScale_tendsto_atTop (m : ℕ) :
    Tendsto (fullTetrationScale m) atTop atTop := by
  match m with
  | 0 => exact Real.tendsto_log_atTop
  | 1 => exact tendsto_id
  | 2 => exact Real.tendsto_exp_atTop
  | k + 3 => exact tendsto_tetration_atTop (k + 2) (by omega)

/-- **Uniform Super-Polynomial Rung Dominance:**
For every `m, M : ℕ`, `(fullTetrationScale m x)^M / fullTetrationScale (m + 1) x → 0` as `x → +∞`. -/
theorem fullTetrationScale_pow_div_succ_tendsto_zero (m M : ℕ) :
    Tendsto (fun x : ℝ => (fullTetrationScale m x) ^ M / fullTetrationScale (m + 1) x)
      atTop (nhds 0) := by
  match m with
  | 0 => simpa [fullTetrationScale] using tendsto_log_pow_div_id M
  | 1 => simpa [fullTetrationScale] using tendsto_id_pow_div_exp M
  | 2 => simpa [fullTetrationScale] using tendsto_exp_pow_div_tetration_two M
  | k + 3 => simpa [fullTetrationScale] using tendsto_tetration_pow_div_succ (k + 2) (by omega) M

/-! ## Section 2: General Growth-Chain Elimination & Unbounded-Domain Master Theorems -/

/-- A countable real growth chain `g : ℕ → ℝ → ℝ` where each `g m → +∞` and
`(g m)^M / g (m + 1) → 0` as `x → +∞`. -/
structure IsSuperPolyGrowthChain (g : ℕ → ℝ → ℝ) : Prop where
  tendsto_atTop : ∀ m : ℕ, Tendsto (g m) atTop atTop
  pow_div_succ : ∀ m M : ℕ, Tendsto (fun s : ℝ => (g m s) ^ M / g (m + 1) s) atTop (nhds 0)

theorem IsSuperPolyGrowthChain.eventually_ge_one {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g)
    (m : ℕ) : ∀ᶠ s in atTop, 1 ≤ g m s :=
  (hg.tendsto_atTop m).eventually_ge_atTop 1

theorem IsSuperPolyGrowthChain.eventually_le_succ {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g)
    (m : ℕ) : ∀ᶠ s in atTop, g m s ≤ g (m + 1) s := by
  have hlt1 : ∀ᶠ s in atTop, (g m s) ^ 1 / g (m + 1) s < 1 :=
    (hg.pow_div_succ m 1).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hlt1, hg.eventually_ge_one (m + 1)] with s hdiv hg1
  have hpos : 0 < g (m + 1) s := by linarith
  have hle := (div_lt_one hpos).mp hdiv
  simpa using hle.le

theorem IsSuperPolyGrowthChain.eventually_le {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g)
    {i j : ℕ} (hij : i ≤ j) : ∀ᶠ s in atTop, g i s ≤ g j s := by
  induction hij with
  | refl => exact Eventually.of_forall fun _ => le_rfl
  | @step k _ ih =>
    filter_upwards [ih, hg.eventually_le_succ k] with s h1 h2
    exact le_trans h1 h2

/-- Descending `r`-tuple from a growth chain `g`, placing the fastest scale `g (r - 1)` at index `0`. -/
noncomputable def chainDesc (g : ℕ → ℝ → ℝ) (r : ℕ) : Fin r → ℝ → ℂ :=
  fun i s => (g (r - 1 - i.1) s : ℂ)

/-- Descending growth-chain sequence elimination along any `a_n → +∞`. -/
theorem tendstoZeroImpliesZero_chainDesc {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g)
    (r : ℕ) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    TendstoZeroImpliesZero (fun i n => chainDesc g r i (a n)) := by
  induction r with
  | zero => exact tendstoZeroImpliesZero_fin_zero _
  | succ r ih =>
    have hcons_eq : (fun i n => chainDesc g (r + 1) i (a n)) =
        Fin.cons (α := fun _ => ℕ → ℂ)
          (fun n => (g r (a n) : ℂ))
          (fun i n => chainDesc g r i (a n)) := by
      ext i n
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [chainDesc]
      · simp only [Fin.cons_succ, chainDesc, Fin.val_succ]
        have hsub : r + 1 - 1 - (j.1 + 1) = r - 1 - j.1 := by omega
        rw [hsub]
    rw [hcons_eq]
    refine tendstoZeroImpliesZero_cons _ _ ih ?_ ?_
    · filter_upwards [ha.eventually (hg.eventually_ge_one r)] with n hn
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hn
    · intro q
      cases r with
      | zero =>
        have hqC : q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
          ext m
          rw [Subsingleton.elim m 0, MvPolynomial.coeff_C]
          simp [MvPolynomial.constantCoeff]
        rw [hqC]
        simp only [MvPolynomial.eval_C]
        have hinv : Tendsto (fun n => (g 0 (a n))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((hg.tendsto_atTop 0).comp ha)
        have h0 : Tendsto (fun n => ‖MvPolynomial.constantCoeff q‖ * (g 0 (a n))⁻¹)
            atTop (nhds 0) := by
          simpa using hinv.const_mul ‖MvPolynomial.constantCoeff q‖
        refine squeeze_zero_norm' ?_ h0
        filter_upwards [ha.eventually (hg.eventually_ge_one 0)] with n hn
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_eq_mul_inv]
      | succ m =>
        obtain ⟨C, _, d, hbound⟩ := mvPoly_eventually_norm_le
          (fun i n => chainDesc g (m + 1) i (a n))
          (fun n => g m (a n))
          (ha.eventually (hg.eventually_ge_one m))
          (fun i => by
            filter_upwards [ha.eventually (hg.eventually_ge_one (m - i.1)),
              ha.eventually (hg.eventually_le (Nat.sub_le m i.1))] with n hn1 hnle
            simp only [chainDesc, Nat.add_sub_cancel, Complex.norm_real]
            rw [Real.norm_of_nonneg (by linarith)]
            exact hnle)
          q
        have hdiv0 := ((hg.pow_div_succ m d).comp ha).const_mul C
        rw [mul_zero] at hdiv0
        refine squeeze_zero_norm' ?_ hdiv0
        filter_upwards [hbound, ha.eventually (hg.eventually_ge_one (m + 1))] with n hbn hn1
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        dsimp [Function.comp]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hbn (by linarith)

/-- Ascending growth-chain sequence elimination along any sequence `a_n → +∞`. -/
theorem mvPoly_eq_zero_of_growth_chain_seq {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g)
    (r : ℕ) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    TendstoZeroImpliesZero (fun (i : Fin r) n => (g i.1 (a n) : ℂ)) := by
  intro P hP
  let P_rev : MvPolynomial (Fin r) ℂ := MvPolynomial.rename Fin.rev P
  have hPrev : P_rev = 0 := by
    apply tendstoZeroImpliesZero_chainDesc hg r ha P_rev
    refine hP.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [P_rev]
    rw [MvPolynomial.eval_rename]
    have hfun : (fun i : Fin r => (g i.1 (a n) : ℂ)) =
        (fun i : Fin r => chainDesc g r i (a n)) ∘ Fin.rev := by
      ext i
      dsimp only [Function.comp_apply, chainDesc]
      rw [Fin.val_rev]
      have hi : i.1 < r := i.2
      have hsub : r - 1 - (r - (i.1 + 1)) = i.1 := by omega
      rw [hsub]
    rw [hfun]
  exact MvPolynomial.rename_injective _ Fin.rev_injective (by simpa [P_rev] using hPrev)

/-- `fullTetrationScale` forms a verified super-polynomial growth chain on `ℝ`. -/
theorem isSuperPolyGrowthChain_fullTetrationScale :
    IsSuperPolyGrowthChain fullTetrationScale where
  tendsto_atTop := fullTetrationScale_tendsto_atTop
  pow_div_succ := fullTetrationScale_pow_div_succ_tendsto_zero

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

/-- Descending algebraic independence from `ℂ` to `ℝ` for real-valued function families. -/
theorem algIndep_real_of_complex {ι X : Type*} (f : ι → X → ℝ)
    (hf : AlgebraicIndependent ℂ (fun i x => (f i x : ℂ))) :
    AlgebraicIndependent ℝ f := by
  rw [algebraicIndependent_iff]
  intro P hP
  let PC : MvPolynomial ι ℂ := MvPolynomial.map (algebraMap ℝ ℂ) P
  have hPC : MvPolynomial.aeval (fun i x => (f i x : ℂ)) PC = 0 := by
    ext x
    have hx := congrFun hP x
    rw [aeval_fun_apply_ring, Pi.zero_apply] at hx
    rw [aeval_fun_apply_ring, Pi.zero_apply]
    dsimp only [PC]
    rw [eval_map_ofReal, hx, Complex.ofReal_zero]
  have hPC0 : PC = 0 := (algebraicIndependent_iff.mp hf) PC hPC
  exact MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    (by simpa [PC] using hPC0)

/-- **Master Unbounded-Domain Growth-Chain Independence (`ℂ`):**
If `φ : X → ℝ` is unbounded above and `g` is a super-polynomial growth chain, then for every `r : ℕ`,
`i ↦ (g i.1 (φ x) : ℂ)` is algebraically independent over `ℂ` in `X → ℂ`. -/
theorem algIndep_growth_chain_of_unbounded {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g)
    {X : Type*} {φ : X → ℝ} (hφ : ∀ B : ℝ, ∃ x : X, B ≤ φ x) (r : ℕ) :
    AlgebraicIndependent ℂ (fun (i : Fin r) (x : X) => (g i.1 (φ x) : ℂ)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  let xSeq : ℕ → X := fun n => Classical.choose (hφ (n : ℝ))
  have hxSeq : ∀ n : ℕ, (n : ℝ) ≤ φ (xSeq n) := fun n => Classical.choose_spec (hφ (n : ℝ))
  have ha : Tendsto (fun n : ℕ => φ (xSeq n)) atTop atTop :=
    tendsto_atTop_mono hxSeq tendsto_natCast_atTop_atTop
  apply mvPoly_eq_zero_of_growth_chain_seq hg r ha P
  have hzero : (fun n : ℕ =>
      MvPolynomial.eval (fun i : Fin r => (g i.1 (φ (xSeq n)) : ℂ)) P) = fun _ => 0 := by
    ext n
    have hn := congrFun hP (xSeq n)
    rw [aeval_fun_apply_ring, Pi.zero_apply] at hn
    exact hn
  rw [hzero]
  exact tendsto_const_nhds

/-- **Master Unbounded-Domain Growth-Chain Independence (`ℝ`):**
Real-scalar version of `algIndep_growth_chain_of_unbounded`. -/
theorem algIndep_growth_chain_of_unbounded_real {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g)
    {X : Type*} {φ : X → ℝ} (hφ : ∀ B : ℝ, ∃ x : X, B ≤ φ x) (r : ℕ) :
    AlgebraicIndependent ℝ (fun (i : Fin r) (x : X) => g i.1 (φ x)) :=
  algIndep_real_of_complex _ (algIndep_growth_chain_of_unbounded hg hφ r)

/-- Any `r`-prefix of `fullTetrationScale` pulled back along an unbounded map `φ : X → ℝ`
is algebraically independent over `ℂ`. -/
theorem algIndep_fullTetrationScale_of_unbounded {X : Type*} {φ : X → ℝ}
    (hφ : ∀ B : ℝ, ∃ x : X, B ≤ φ x) (r : ℕ) :
    AlgebraicIndependent ℂ (fun (i : Fin r) (x : X) => (fullTetrationScale i.1 (φ x) : ℂ)) :=
  algIndep_growth_chain_of_unbounded isSuperPolyGrowthChain_fullTetrationScale hφ r

/-- Real-scalar version of `algIndep_fullTetrationScale_of_unbounded`. -/
theorem algIndep_fullTetrationScale_of_unbounded_real {X : Type*} {φ : X → ℝ}
    (hφ : ∀ B : ℝ, ∃ x : X, B ≤ φ x) (r : ℕ) :
    AlgebraicIndependent ℝ (fun (i : Fin r) (x : X) => fullTetrationScale i.1 (φ x)) :=
  algIndep_growth_chain_of_unbounded_real isSuperPolyGrowthChain_fullTetrationScale hφ r

/-! ## Section 3: All-Height Real Tetration Algebraic Independence on `Set.Ioi (1 : ℝ)` -/

/-- Every ray `Set.Ioi a` (`(a, ∞)`) contains points arbitrarily large in `ℝ`. -/
theorem exists_ge_in_Ioi (a B : ℝ) : ∃ x : Set.Ioi a, B ≤ x.1 := by
  refine ⟨⟨max B (a + 1), ?_⟩, le_max_left B (a + 1)⟩
  exact lt_of_lt_of_le (by linarith) (le_max_right B (a + 1))

/-- Arbitrary-prefix algebraic independence of `fullTetrationScale` over `ℂ` on `Set.Ioi (1 : ℝ)`. -/
theorem algIndep_fullTetrationScale_Ioi (r : ℕ) :
    AlgebraicIndependent ℂ
      (fun (i : Fin r) (x : Set.Ioi (1 : ℝ)) => (fullTetrationScale i.1 x.1 : ℂ)) :=
  algIndep_fullTetrationScale_of_unbounded (exists_ge_in_Ioi 1) r

/-- Arbitrary-prefix algebraic independence of `fullTetrationScale` over `ℝ` on `Set.Ioi (1 : ℝ)`. -/
theorem algIndep_fullTetrationScale_Ioi_real (r : ℕ) :
    AlgebraicIndependent ℝ
      (fun (i : Fin r) (x : Set.Ioi (1 : ℝ)) => fullTetrationScale i.1 x.1) :=
  algIndep_fullTetrationScale_of_unbounded_real (exists_ge_in_Ioi 1) r

/-- The canonical `(h + 2)`-tuple `(log x, x, e^x, ^2 x, ..., ^h x)` on `Set.Ioi (1 : ℝ)`
valued in `ℂ` (for `h = 0`, `(log x, x)`). -/
noncomputable def realTetrationTowerIoi (h : ℕ) : Fin (h + 2) → Set.Ioi (1 : ℝ) → ℂ :=
  fun i x => (fullTetrationScale i.1 x.1 : ℂ)

/-- Real-valued version of `realTetrationTowerIoi h` on `Set.Ioi (1 : ℝ)`. -/
noncomputable def realTetrationTowerIoiReal (h : ℕ) : Fin (h + 2) → Set.Ioi (1 : ℝ) → ℝ :=
  fun i x => fullTetrationScale i.1 x.1

/-- **Primary All-Height Theorem (`ℂ`):**
For EVERY height `h : ℕ`, the `(h + 2)` functions `(log x, x, e^x, ^2 x, ..., ^h x)` on
`Set.Ioi (1 : ℝ)` are unconditionally algebraically independent over `ℂ`. -/
theorem algIndep_real_tetration_tower_Ioi (h : ℕ) :
    AlgebraicIndependent ℂ (realTetrationTowerIoi h) :=
  algIndep_fullTetrationScale_Ioi (h + 2)

/-- **Primary All-Height Theorem (`ℝ`):**
For EVERY height `h : ℕ`, the `(h + 2)` functions `(log x, x, e^x, ^2 x, ..., ^h x)` on
`Set.Ioi (1 : ℝ)` are unconditionally algebraically independent over `ℝ`. -/
theorem algIndep_real_tetration_tower_Ioi_real (h : ℕ) :
    AlgebraicIndependent ℝ (realTetrationTowerIoiReal h) :=
  algIndep_fullTetrationScale_Ioi_real (h + 2)

/-- **Family C (`ℂ`, `(h + 3)` functions for all `h : ℕ`):**
`(log x, x, e^x, ^2 x, ..., ^(h+1) x)` on `Set.Ioi (1 : ℝ)` are algebraically independent over `ℂ`. -/
theorem algIndep_log_id_exp_tetration_Ioi (h : ℕ) :
    AlgebraicIndependent ℂ
      (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
        (fun x : Set.Ioi (1 : ℝ) => (Real.log x.1 : ℂ))
        (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
          (fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ))
          (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
            (fun x : Set.Ioi (1 : ℝ) => (Real.exp x.1 : ℂ))
            (fun (k : Fin h) (x : Set.Ioi (1 : ℝ)) =>
              (PiTower.tetration x.1 (k.1 + 2) : ℂ))))) := by
  have heq :
      Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
        (fun x : Set.Ioi (1 : ℝ) => (Real.log x.1 : ℂ))
        (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
          (fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ))
          (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
            (fun x : Set.Ioi (1 : ℝ) => (Real.exp x.1 : ℂ))
            (fun (k : Fin h) (x : Set.Ioi (1 : ℝ)) =>
              (PiTower.tetration x.1 (k.1 + 2) : ℂ)))) =
      realTetrationTowerIoi (h + 1) := by
    ext i x
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun m => ?_) j
    refine Fin.cases rfl (fun _ => rfl) m
  rw [heq]
  exact algIndep_real_tetration_tower_Ioi (h + 1)

/-- **Family C (`ℝ`, `(h + 3)` functions for all `h : ℕ`):**
`(log x, x, e^x, ^2 x, ..., ^(h+1) x)` on `Set.Ioi (1 : ℝ)` are algebraically independent over `ℝ`. -/
theorem algIndep_log_id_exp_tetration_Ioi_real (h : ℕ) :
    AlgebraicIndependent ℝ
      (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℝ)
        (fun x : Set.Ioi (1 : ℝ) => Real.log x.1)
        (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℝ)
          (fun x : Set.Ioi (1 : ℝ) => x.1)
          (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℝ)
            (fun x : Set.Ioi (1 : ℝ) => Real.exp x.1)
            (fun (k : Fin h) (x : Set.Ioi (1 : ℝ)) =>
              PiTower.tetration x.1 (k.1 + 2))))) := by
  refine algIndep_real_of_complex _ ?_
  have heq :
      (fun i (x : Set.Ioi (1 : ℝ)) =>
        ((Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℝ)
          (fun y : Set.Ioi (1 : ℝ) => Real.log y.1)
          (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℝ)
            (fun y : Set.Ioi (1 : ℝ) => y.1)
            (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℝ)
              (fun y : Set.Ioi (1 : ℝ) => Real.exp y.1)
              (fun (k : Fin h) (y : Set.Ioi (1 : ℝ)) =>
                PiTower.tetration y.1 (k.1 + 2)))) i x : ℝ) : ℂ)) =
      Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
        (fun x : Set.Ioi (1 : ℝ) => (Real.log x.1 : ℂ))
        (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
          (fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ))
          (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
            (fun x : Set.Ioi (1 : ℝ) => (Real.exp x.1 : ℂ))
            (fun (k : Fin h) (x : Set.Ioi (1 : ℝ)) =>
              (PiTower.tetration x.1 (k.1 + 2) : ℂ)))) := by
    ext i x
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun m => ?_) j
    refine Fin.cases rfl (fun _ => rfl) m
  rw [heq]
  exact algIndep_log_id_exp_tetration_Ioi h

/-- **Family A (`ℂ`, `(h + 1)` pure tetration functions for all `h : ℕ`):**
`(x, ^2 x, ^3 x, ..., ^(h+1) x)` on `Set.Ioi (1 : ℝ)` are algebraically independent over `ℂ`. -/
theorem algIndep_pure_tetration_Ioi (h : ℕ) :
    AlgebraicIndependent ℂ
      (fun (k : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) =>
        (PiTower.tetration x.1 (k.1 + 1) : ℂ)) := by
  let σ : Fin (h + 1) → Fin (h + 3) :=
    Fin.cons ⟨1, by omega⟩ (fun m : Fin h => ⟨m.1 + 3, by omega⟩)
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    revert hab
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
    · rfl
    · have hval := congrArg Fin.val hab
      simp [σ] at hval
    · have hval := congrArg Fin.val hab
      simp [σ] at hval
    · have hval := congrArg Fin.val hab
      simp [σ] at hval
      exact congrArg Fin.succ (Fin.ext (by omega))
  have hcomp := (algIndep_real_tetration_tower_Ioi (h + 1)).comp σ hσ_inj
  have heq : realTetrationTowerIoi (h + 1) ∘ σ =
      (fun (k : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) =>
        (PiTower.tetration x.1 (k.1 + 1) : ℂ)) := by
    ext k x
    refine Fin.cases ?_ (fun m => ?_) k
    · simp [σ, realTetrationTowerIoi]
    · simp [σ, realTetrationTowerIoi]
  rwa [heq] at hcomp

/-- **Family A (`ℝ`, `(h + 1)` pure tetration functions for all `h : ℕ`):**
`(x, ^2 x, ^3 x, ..., ^(h+1) x)` on `Set.Ioi (1 : ℝ)` are algebraically independent over `ℝ`. -/
theorem algIndep_pure_tetration_Ioi_real (h : ℕ) :
    AlgebraicIndependent ℝ
      (fun (k : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) => PiTower.tetration x.1 (k.1 + 1)) :=
  algIndep_real_of_complex _ (algIndep_pure_tetration_Ioi h)

/-- **Family B (`ℂ`, `(h + 2)` functions for all `h : ℕ`):**
`(log x, x, ^2 x, ..., ^(h+1) x)` on `Set.Ioi (1 : ℝ)` are algebraically independent over `ℂ`. -/
theorem algIndep_log_and_tetration_Ioi (h : ℕ) :
    AlgebraicIndependent ℂ
      (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
        (fun x : Set.Ioi (1 : ℝ) => (Real.log x.1 : ℂ))
        (fun (k : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) =>
          (PiTower.tetration x.1 (k.1 + 1) : ℂ))) := by
  let τ : Fin (h + 2) → Fin (h + 3) :=
    Fin.cons ⟨0, by omega⟩ (Fin.cons ⟨1, by omega⟩ (fun m : Fin h => ⟨m.1 + 3, by omega⟩))
  have hτ_inj : Function.Injective τ := by
    intro a b hab
    revert hab
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
    · rfl
    · have hval := congrArg Fin.val hab
      revert hval
      refine Fin.cases ?_ (fun m => ?_) j <;> intro hval <;> simp [τ] at hval
    · have hval := congrArg Fin.val hab
      revert hval
      refine Fin.cases ?_ (fun m => ?_) i <;> intro hval <;> simp [τ] at hval
    · have hval := congrArg Fin.val hab
      congr 1
      revert hval
      refine Fin.cases ?_ (fun m => ?_) i <;> refine Fin.cases ?_ (fun n => ?_) j <;> intro hval
      · rfl
      · simp [τ] at hval
      · simp [τ] at hval
      · simp [τ] at hval
        exact congrArg Fin.succ (Fin.ext (by omega))
  have hcomp := (algIndep_real_tetration_tower_Ioi (h + 1)).comp τ hτ_inj
  have heq : realTetrationTowerIoi (h + 1) ∘ τ =
      Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
        (fun x : Set.Ioi (1 : ℝ) => (Real.log x.1 : ℂ))
        (fun (k : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) =>
          (PiTower.tetration x.1 (k.1 + 1) : ℂ)) := by
    ext j x
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [τ, realTetrationTowerIoi]
    · refine Fin.cases ?_ (fun m => ?_) k <;> simp [τ, realTetrationTowerIoi]
  rwa [heq] at hcomp

/-- **Family B (`ℝ`, `(h + 2)` functions for all `h : ℕ`):**
`(log x, x, ^2 x, ..., ^(h+1) x)` on `Set.Ioi (1 : ℝ)` are algebraically independent over `ℝ`. -/
theorem algIndep_log_and_tetration_Ioi_real (h : ℕ) :
    AlgebraicIndependent ℝ
      (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℝ)
        (fun x : Set.Ioi (1 : ℝ) => Real.log x.1)
        (fun (k : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) => PiTower.tetration x.1 (k.1 + 1))) :=
  algIndep_real_of_complex _ (by
    have hC := algIndep_log_and_tetration_Ioi h
    have heq :
        (fun j (x : Set.Ioi (1 : ℝ)) =>
          ((Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℝ)
            (fun y : Set.Ioi (1 : ℝ) => Real.log y.1)
            (fun (k : Fin (h + 1)) (y : Set.Ioi (1 : ℝ)) =>
              PiTower.tetration y.1 (k.1 + 1)) j x : ℝ) : ℂ)) =
        Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
          (fun x : Set.Ioi (1 : ℝ) => (Real.log x.1 : ℂ))
          (fun (k : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) =>
            (PiTower.tetration x.1 (k.1 + 1) : ℂ)) := by
      ext j x
      refine Fin.cases rfl (fun _ => rfl) j
    rwa [heq])

/-- Exact transcendence degree `trdeg_ℂ = h + 2` for the `ℂ`-subalgebra generated by
`(log x, x, e^x, ^2 x, ..., ^h x)` on `Set.Ioi (1 : ℝ)`. -/
theorem trdeg_adjoin_real_tetration_tower_Ioi (h : ℕ) :
    Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range (realTetrationTowerIoi h))) = h + 2 := by
  have heq := (algIndep_real_tetration_tower_Ioi h).aevalEquiv.symm.trdeg_eq
  rw [heq, MvPolynomial.trdeg_of_isDomain]
  simp

/-- Top-rung transcendence: for every `h : ℕ`, `x ↦ PiTower.tetration x (h + 2)` is transcendental
over `ℂ[log x, x, e^x, ^2 x, ..., ^(h+1) x]` on `Set.Ioi (1 : ℝ)`. -/
theorem transcendental_tetration_over_lower_Ioi (h : ℕ) :
    Transcendental
      (Algebra.adjoin ℂ (Set.range (realTetrationTowerIoi (h + 1))))
      (fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 (h + 2) : ℂ)) := by
  let S_idx : Set (Fin (h + 4)) := {i : Fin (h + 4) | i.1 < h + 3}
  have hnot : Fin.last (h + 3) ∉ S_idx := by
    simp [S_idx]
  have himg : realTetrationTowerIoi (h + 2) '' S_idx =
      Set.range (realTetrationTowerIoi (h + 1)) := by
    ext f
    simp only [S_idx, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.1, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.1, by omega⟩, j.2, rfl⟩
  have htop : realTetrationTowerIoi (h + 2) (Fin.last (h + 3)) =
      (fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 (h + 2) : ℂ)) := by
    ext x
    simp [realTetrationTowerIoi]
  rw [← himg, ← htop]
  exact (algIndep_real_tetration_tower_Ioi (h + 2)).transcendental_adjoin
    (s := S_idx) (i := Fin.last (h + 3)) hnot

/-- Pure-tetration top-rung transcendence: for every `h : ℕ`, `^(h + 2) x` is transcendental
over `ℝ[x, ^2 x, ..., ^(h + 1) x]` on `Set.Ioi (1 : ℝ)`. -/
theorem transcendental_pure_tetration_succ_Ioi_real (h : ℕ) :
    Transcendental
      (Algebra.adjoin ℝ
        (Set.range (fun (k : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) =>
          PiTower.tetration x.1 (k.1 + 1))))
      (fun x : Set.Ioi (1 : ℝ) => PiTower.tetration x.1 (h + 2)) := by
  let S_idx : Set (Fin (h + 2)) := {i : Fin (h + 2) | i.1 < h + 1}
  have hnot : Fin.last (h + 1) ∉ S_idx := by
    simp [S_idx]
  let F : Fin (h + 2) → Set.Ioi (1 : ℝ) → ℝ :=
    fun k x => PiTower.tetration x.1 (k.1 + 1)
  have himg : F '' S_idx =
      Set.range (fun (k : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) =>
        PiTower.tetration x.1 (k.1 + 1)) := by
    ext f
    simp only [S_idx, F, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.1, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.1, by omega⟩, j.2, rfl⟩
  have htop : F (Fin.last (h + 1)) =
      (fun x : Set.Ioi (1 : ℝ) => PiTower.tetration x.1 (h + 2)) := rfl
  rw [← himg, ← htop]
  exact (algIndep_pure_tetration_Ioi_real (h + 1)).transcendental_adjoin
    (s := S_idx) (i := Fin.last (h + 1)) hnot

/-! ## Section 4: Unbounded Subsets `S ⊆ Set.Ioi (1 : ℝ)`, Rays `Set.Ioi a`, and Discrete `ℕ` Sequences -/

/-- Any set `S : Set ℝ` not bounded above contains elements `≥ B` for every `B : ℝ`. -/
theorem exists_ge_of_not_bddAbove {S : Set ℝ} (hS : ¬ BddAbove S) (B : ℝ) :
    ∃ x : S, B ≤ x.1 := by
  by_contra h
  push Not at h
  exact hS ⟨B, fun y hy => (h ⟨y, hy⟩).le⟩

/-- All-height algebraic independence over `ℂ` on any unbounded subset `S : Set ℝ` (`¬ BddAbove S`). -/
theorem algIndep_real_tetration_tower_of_not_bddAbove {S : Set ℝ} (hS : ¬ BddAbove S) (h : ℕ) :
    AlgebraicIndependent ℂ
      (fun (i : Fin (h + 2)) (x : S) => (fullTetrationScale i.1 x.1 : ℂ)) :=
  algIndep_fullTetrationScale_of_unbounded (exists_ge_of_not_bddAbove hS) (h + 2)

/-- All-height algebraic independence over `ℝ` on any unbounded subset `S : Set ℝ` (`¬ BddAbove S`). -/
theorem algIndep_real_tetration_tower_of_not_bddAbove_real {S : Set ℝ} (hS : ¬ BddAbove S)
    (h : ℕ) :
    AlgebraicIndependent ℝ
      (fun (i : Fin (h + 2)) (x : S) => fullTetrationScale i.1 x.1) :=
  algIndep_fullTetrationScale_of_unbounded_real (exists_ge_of_not_bddAbove hS) (h + 2)

/-- All-height algebraic independence over `ℂ` on any unbounded subset `S ⊆ Set.Ioi (1 : ℝ)`. -/
theorem algIndep_real_tetration_tower_subset_Ioi {S : Set ℝ} (_hsub : S ⊆ Set.Ioi (1 : ℝ))
    (hS : ¬ BddAbove S) (h : ℕ) :
    AlgebraicIndependent ℂ
      (fun (i : Fin (h + 2)) (x : S) => (fullTetrationScale i.1 x.1 : ℂ)) :=
  algIndep_real_tetration_tower_of_not_bddAbove hS h

/-- All-height algebraic independence over `ℝ` on any unbounded subset `S ⊆ Set.Ioi (1 : ℝ)`. -/
theorem algIndep_real_tetration_tower_subset_Ioi_real {S : Set ℝ} (_hsub : S ⊆ Set.Ioi (1 : ℝ))
    (hS : ¬ BddAbove S) (h : ℕ) :
    AlgebraicIndependent ℝ
      (fun (i : Fin (h + 2)) (x : S) => fullTetrationScale i.1 x.1) :=
  algIndep_real_tetration_tower_of_not_bddAbove_real hS h

/-- All-height algebraic independence over `ℂ` on any ray `Set.Ioi a` (e.g. `a ≥ 1`). -/
theorem algIndep_real_tetration_tower_Ioi_of_ge_one (a : ℝ) (h : ℕ) :
    AlgebraicIndependent ℂ
      (fun (i : Fin (h + 2)) (x : Set.Ioi a) => (fullTetrationScale i.1 x.1 : ℂ)) :=
  algIndep_fullTetrationScale_of_unbounded (exists_ge_in_Ioi a) (h + 2)

/-- All-height algebraic independence over `ℝ` on any ray `Set.Ioi a` (e.g. `a ≥ 1`). -/
theorem algIndep_real_tetration_tower_Ioi_of_ge_one_real (a : ℝ) (h : ℕ) :
    AlgebraicIndependent ℝ
      (fun (i : Fin (h + 2)) (x : Set.Ioi a) => fullTetrationScale i.1 x.1) :=
  algIndep_fullTetrationScale_of_unbounded_real (exists_ge_in_Ioi a) (h + 2)

/-- Exact natural-number right-associative tetration `natTetration b k`. -/
def natTetration (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => b ^ natTetration b k

@[simp]
theorem natTetration_zero (b : ℕ) : natTetration b 0 = 1 := rfl

@[simp]
theorem natTetration_succ (b k : ℕ) : natTetration b (k + 1) = b ^ natTetration b k := rfl

theorem cast_natTetration_eq_tetration (n k : ℕ) :
    ((natTetration n k : ℕ) : ℝ) = PiTower.tetration (n : ℝ) k := by
  induction k with
  | zero => simp [natTetration, PiTower.tetration_zero]
  | succ k ih =>
    simp only [natTetration, PiTower.tetration_succ, Nat.cast_pow]
    rw [← ih, Real.rpow_natCast]

/-- **Discrete `ℕ`-Sequence Corollary (`ℂ`):**
For every `h : ℕ`, the discrete sequences `n ↦ (log n, n, e^n, ^2 n, ..., ^h n)` on `ℕ`
are algebraically independent over `ℂ`. -/
theorem algIndep_nat_tetration_tower (h : ℕ) :
    AlgebraicIndependent ℂ
      (fun (i : Fin (h + 2)) (n : ℕ) => (fullTetrationScale i.1 (n : ℝ) : ℂ)) :=
  algIndep_fullTetrationScale_of_unbounded exists_nat_ge (h + 2)

/-- **Discrete `ℕ`-Sequence Corollary (`ℝ`):**
For every `h : ℕ`, the discrete sequences `n ↦ (log n, n, e^n, ^2 n, ..., ^h n)` on `ℕ`
are algebraically independent over `ℝ`. -/
theorem algIndep_nat_tetration_tower_real (h : ℕ) :
    AlgebraicIndependent ℝ
      (fun (i : Fin (h + 2)) (n : ℕ) => fullTetrationScale i.1 (n : ℝ)) :=
  algIndep_fullTetrationScale_of_unbounded_real exists_nat_ge (h + 2)

/-- Discrete `ℕ`-sequence algebraic independence over `ℂ` of `n ↦ (n, e^n, ^2 n, ..., ^(h+1) n)`. -/
theorem algIndep_nat_id_exp_tetration (h : ℕ) :
    AlgebraicIndependent ℂ
      (Fin.cons (α := fun _ => ℕ → ℂ)
        (fun n : ℕ => ((n : ℝ) : ℂ))
        (Fin.cons (α := fun _ => ℕ → ℂ)
          (fun n : ℕ => (Real.exp (n : ℝ) : ℂ))
          (fun (k : Fin h) (n : ℕ) => (PiTower.tetration (n : ℝ) (k.1 + 2) : ℂ)))) := by
  let σ : Fin (h + 2) → Fin (h + 3) := fun i => i.succ
  have hcomp := (algIndep_nat_tetration_tower (h + 1)).comp σ (Fin.succ_injective (h + 2))
  have heq :
      (fun (i : Fin (h + 3)) (n : ℕ) => (fullTetrationScale i.1 (n : ℝ) : ℂ)) ∘ σ =
      Fin.cons (α := fun _ => ℕ → ℂ)
        (fun n : ℕ => ((n : ℝ) : ℂ))
        (Fin.cons (α := fun _ => ℕ → ℂ)
          (fun n : ℕ => (Real.exp (n : ℝ) : ℂ))
          (fun (k : Fin h) (n : ℕ) => (PiTower.tetration (n : ℝ) (k.1 + 2) : ℂ))) := by
    ext i n
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun _ => rfl) j
  rwa [heq] at hcomp

/-- Discrete `Set.Ici (2 : ℕ)` algebraic independence over `ℂ` of
`n ↦ (n, e^n, ^2 n, ..., ^(h+1) n)` for `n ≥ 2`. -/
theorem algIndep_nat_id_exp_tetration_Ici_two (h : ℕ) :
    AlgebraicIndependent ℂ
      (Fin.cons (α := fun _ => Set.Ici (2 : ℕ) → ℂ)
        (fun n : Set.Ici (2 : ℕ) => ((n.1 : ℝ) : ℂ))
        (Fin.cons (α := fun _ => Set.Ici (2 : ℕ) → ℂ)
          (fun n : Set.Ici (2 : ℕ) => (Real.exp (n.1 : ℝ) : ℂ))
          (fun (k : Fin h) (n : Set.Ici (2 : ℕ)) =>
            (PiTower.tetration (n.1 : ℝ) (k.1 + 2) : ℂ)))) := by
  have hunb : ∀ B : ℝ, ∃ n : Set.Ici (2 : ℕ), B ≤ (n.1 : ℝ) := by
    intro B
    obtain ⟨m, hm⟩ := exists_nat_ge B
    refine ⟨⟨m + 2, by simp⟩, ?_⟩
    push_cast
    linarith
  let σ : Fin (h + 2) → Fin (h + 3) := fun i => i.succ
  have hcomp := (algIndep_fullTetrationScale_of_unbounded hunb (h + 3)).comp σ
    (Fin.succ_injective (h + 2))
  have heq :
      (fun (i : Fin (h + 3)) (n : Set.Ici (2 : ℕ)) => (fullTetrationScale i.1 (n.1 : ℝ) : ℂ)) ∘ σ =
      Fin.cons (α := fun _ => Set.Ici (2 : ℕ) → ℂ)
        (fun n : Set.Ici (2 : ℕ) => ((n.1 : ℝ) : ℂ))
        (Fin.cons (α := fun _ => Set.Ici (2 : ℕ) → ℂ)
          (fun n : Set.Ici (2 : ℕ) => (Real.exp (n.1 : ℝ) : ℂ))
          (fun (k : Fin h) (n : Set.Ici (2 : ℕ)) =>
            (PiTower.tetration (n.1 : ℝ) (k.1 + 2) : ℂ))) := by
    ext i n
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun _ => rfl) j
  rwa [heq] at hcomp

/-- Exact natural-number tetration sequence independence on `n ≥ 2` over `ℂ`:
`(n, ^2 n, ..., ^(h+1) n)` are algebraically independent over `ℂ` on `Set.Ici (2 : ℕ)`. -/
theorem algIndep_natTetration_seq_Ici_two (h : ℕ) :
    AlgebraicIndependent ℂ
      (fun (k : Fin (h + 1)) (n : Set.Ici (2 : ℕ)) => (natTetration n.1 (k.1 + 1) : ℂ)) := by
  have hunb : ∀ B : ℝ, ∃ n : Set.Ici (2 : ℕ), B ≤ (n.1 : ℝ) := by
    intro B
    obtain ⟨m, hm⟩ := exists_nat_ge B
    refine ⟨⟨m + 2, by simp⟩, ?_⟩
    push_cast
    linarith
  let σ : Fin (h + 1) → Fin (h + 3) :=
    Fin.cons ⟨1, by omega⟩ (fun m : Fin h => ⟨m.1 + 3, by omega⟩)
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    revert hab
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
    · rfl
    · have hval := congrArg Fin.val hab
      simp [σ] at hval
    · have hval := congrArg Fin.val hab
      simp [σ] at hval
    · have hval := congrArg Fin.val hab
      simp [σ] at hval
      exact congrArg Fin.succ (Fin.ext (by omega))
  have hcomp := (algIndep_fullTetrationScale_of_unbounded hunb (h + 3)).comp σ hσ_inj
  have heq :
      (fun (i : Fin (h + 3)) (n : Set.Ici (2 : ℕ)) =>
        (fullTetrationScale i.1 (n.1 : ℝ) : ℂ)) ∘ σ =
      (fun (k : Fin (h + 1)) (n : Set.Ici (2 : ℕ)) =>
        (natTetration n.1 (k.1 + 1) : ℂ)) := by
    ext k n
    have hcast : ((natTetration n.1 (k.1 + 1) : ℕ) : ℂ) =
        (PiTower.tetration (n.1 : ℝ) (k.1 + 1) : ℂ) := by
      rw [← Complex.ofReal_natCast, cast_natTetration_eq_tetration]
    rw [hcast]
    refine Fin.cases ?_ (fun m => ?_) k <;> simp [σ]
  rwa [heq] at hcomp

/-! ## Section 5: Height `h = 4` Specializations & O3 Controls -/

/-- **Height `h = 4` Specialization (`ℂ`, 6 functions on `(1, ∞)`):**
`(log x, x, e^x, x^x, ^3 x, ^4 x)` are algebraically independent over `ℂ` on `Set.Ioi (1 : ℝ)`. -/
theorem algIndep_real_tetration_six_Ioi :
    AlgebraicIndependent ℂ
      (![fun x : Set.Ioi (1 : ℝ) => (Real.log x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (Real.exp x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 2 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 3 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 4 : ℂ)] :
        Fin 6 → Set.Ioi (1 : ℝ) → ℂ) := by
  have heq :
      (![fun x : Set.Ioi (1 : ℝ) => (Real.log x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (Real.exp x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 2 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 3 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 4 : ℂ)] :
        Fin 6 → Set.Ioi (1 : ℝ) → ℂ) = realTetrationTowerIoi 4 := by
    ext i x
    fin_cases i <;> rfl
  rw [heq]
  exact algIndep_real_tetration_tower_Ioi 4

/-- **Height `h = 4` Specialization (`ℝ`, 6 functions on `(1, ∞)`):**
`(log x, x, e^x, x^x, ^3 x, ^4 x)` are algebraically independent over `ℝ` on `Set.Ioi (1 : ℝ)`. -/
theorem algIndep_real_tetration_six_Ioi_real :
    AlgebraicIndependent ℝ
      (![fun x : Set.Ioi (1 : ℝ) => Real.log x.1,
         fun x : Set.Ioi (1 : ℝ) => x.1,
         fun x : Set.Ioi (1 : ℝ) => Real.exp x.1,
         fun x : Set.Ioi (1 : ℝ) => PiTower.tetration x.1 2,
         fun x : Set.Ioi (1 : ℝ) => PiTower.tetration x.1 3,
         fun x : Set.Ioi (1 : ℝ) => PiTower.tetration x.1 4] :
        Fin 6 → Set.Ioi (1 : ℝ) → ℝ) :=
  algIndep_real_of_complex _ (by
    have heq :
        (fun i (x : Set.Ioi (1 : ℝ)) =>
          ((![fun y : Set.Ioi (1 : ℝ) => Real.log y.1,
              fun y : Set.Ioi (1 : ℝ) => y.1,
              fun y : Set.Ioi (1 : ℝ) => Real.exp y.1,
              fun y : Set.Ioi (1 : ℝ) => PiTower.tetration y.1 2,
              fun y : Set.Ioi (1 : ℝ) => PiTower.tetration y.1 3,
              fun y : Set.Ioi (1 : ℝ) => PiTower.tetration y.1 4] :
            Fin 6 → Set.Ioi (1 : ℝ) → ℝ) i x : ℂ)) =
        (![fun x : Set.Ioi (1 : ℝ) => (Real.log x.1 : ℂ),
           fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
           fun x : Set.Ioi (1 : ℝ) => (Real.exp x.1 : ℂ),
           fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 2 : ℂ),
           fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 3 : ℂ),
           fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 4 : ℂ)] :
          Fin 6 → Set.Ioi (1 : ℝ) → ℂ) := by
      ext i x
      fin_cases i <;> rfl
    rw [heq]
    exact algIndep_real_tetration_six_Ioi)

/-- Explicit `x ^ x` form of `algIndep_real_tetration_six_Ioi`. -/
theorem algIndep_log_id_exp_xpowx_tet3_tet4_Ioi :
    AlgebraicIndependent ℂ
      (![fun x : Set.Ioi (1 : ℝ) => (Real.log x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (Real.exp x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => ((x.1 ^ x.1 : ℝ) : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 3 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 4 : ℂ)] :
        Fin 6 → Set.Ioi (1 : ℝ) → ℂ) := by
  have heq :
      (![fun x : Set.Ioi (1 : ℝ) => (Real.log x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (Real.exp x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => ((x.1 ^ x.1 : ℝ) : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 3 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 4 : ℂ)] :
        Fin 6 → Set.Ioi (1 : ℝ) → ℂ) =
      (![fun x : Set.Ioi (1 : ℝ) => (Real.log x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (Real.exp x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 2 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 3 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 4 : ℂ)] :
        Fin 6 → Set.Ioi (1 : ℝ) → ℂ) := by
    ext i x
    fin_cases i <;> simp
  rw [heq]
  exact algIndep_real_tetration_six_Ioi

/-- **O3 Control 1a (Algebraic Relation Break):**
Adding `x^2` to `x` on `Set.Ioi (1 : ℝ)` destroys algebraic independence over `ℂ`. -/
theorem o3_not_algIndep_id_and_sq_Ioi :
    ¬ AlgebraicIndependent ℂ
      (![fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ) ^ 2] : Fin 2 → Set.Ioi (1 : ℝ) → ℂ) := by
  rw [algebraicIndependent_iff]
  intro h
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 - (MvPolynomial.X 0) ^ 2
  have hP_eval : MvPolynomial.aeval
      (![fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ) ^ 2] : Fin 2 → Set.Ioi (1 : ℝ) → ℂ) P = 0 := by
    ext x
    simp [P]
  have hP0 : P = 0 := h P hP_eval
  have h10 : MvPolynomial.eval ![(0 : ℂ), (1 : ℂ)] P = 0 := by rw [hP0, map_zero]
  norm_num [P] at h10

/-- **O3 Control 1b (Functional Identity Break):**
Adjoining `exp(log x)` alongside `x` on `Set.Ioi (1 : ℝ)` fails algebraic independence over `ℂ`
because `exp(log x) = x` on `(1, ∞)`. -/
theorem o3_not_algIndep_id_and_exp_log_Ioi :
    ¬ AlgebraicIndependent ℂ
      (![fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (Real.exp (Real.log x.1) : ℂ)] :
        Fin 2 → Set.Ioi (1 : ℝ) → ℂ) := by
  rw [algebraicIndependent_iff]
  intro h
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 - MvPolynomial.X 0
  have hP_eval : MvPolynomial.aeval
      (![fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (Real.exp (Real.log x.1) : ℂ)] :
        Fin 2 → Set.Ioi (1 : ℝ) → ℂ) P = 0 := by
    ext x
    simp only [P, map_sub, MvPolynomial.aeval_X, Pi.sub_apply, Pi.zero_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Real.exp_log (lt_trans zero_lt_one x.2), sub_self]
  have hP0 : P = 0 := h P hP_eval
  have h10 : MvPolynomial.eval ![(0 : ℂ), (1 : ℂ)] P = 0 := by rw [hP0, map_zero]
  norm_num [P] at h10

/-- **O3 Control 2 (Finite-Set Specialization Collapse):**
On ANY finite subset `S : Set ℝ`, EVERY nonempty finite tuple `f : Fin (n + 1) → S → ℂ`
fails `AlgebraicIndependent ℂ f` (witnessed by `∏ x ∈ S, (X_0 - f_0(x))`). -/
theorem o3_not_algIndep_on_finite_set {S : Set ℝ} (hS : S.Finite) {n : ℕ}
    (f : Fin (n + 1) → S → ℂ) :
    ¬ AlgebraicIndependent ℂ f := by
  rw [algebraicIndependent_iff]
  intro h
  let _ : Fintype S := hS.fintype
  let P : MvPolynomial (Fin (n + 1)) ℂ :=
    ∏ x ∈ (Finset.univ : Finset S), (MvPolynomial.X 0 - MvPolynomial.C (f 0 x))
  have hP_eval : MvPolynomial.aeval f P = 0 := by
    ext y
    simp only [P, map_prod, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Finset.prod_apply, Pi.sub_apply, Pi.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
    change f 0 y - algebraMap ℂ (S → ℂ) (f 0 y) y = 0
    simp
  have hP0 : P = 0 := h P hP_eval
  have hP_ne : P ≠ 0 := by
    dsimp [P]
    refine Finset.prod_ne_zero_iff.mpr fun x _ hlin => ?_
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin (n + 1) => f 0 x + 1)) hlin
    simp at hev
  exact hP_ne hP0

/-- **O3 Control 2a (Singleton `{2}` Collapse over `ℂ`):**
Restricting `(log x, x, e^x, ^2 x, ..., ^h x)` to the finite subset `{(2 : ℝ)}` collapses
algebraic independence for every `h : ℕ`. -/
theorem o3_not_algIndep_tetration_tower_on_singleton_two (h : ℕ) :
    ¬ AlgebraicIndependent ℂ
      (fun (i : Fin (h + 2)) (x : ({(2 : ℝ)} : Set ℝ)) =>
        (fullTetrationScale i.1 x.1 : ℂ)) :=
  o3_not_algIndep_on_finite_set (Set.finite_singleton 2) _

/-- **O3 Control 2b (Singleton `{2}` Collapse over `ℚ`):**
Even over `ℚ`, the pure tetration family `(x, ^2 x, ..., ^(h+1) x)` restricted to `{(2 : ℝ)}`
is algebraically dependent (`X_0 - 2 = 0`). -/
theorem o3_not_algIndep_rat_pure_tetration_on_singleton_two (h : ℕ) :
    ¬ AlgebraicIndependent ℚ
      (fun (k : Fin (h + 1)) (x : ({(2 : ℝ)} : Set ℝ)) =>
        PiTower.tetration x.1 (k.1 + 1)) := by
  rw [algebraicIndependent_iff]
  intro hInd
  let P : MvPolynomial (Fin (h + 1)) ℚ := MvPolynomial.X 0 - MvPolynomial.C 2
  have hP_eval : MvPolynomial.aeval
      (fun (k : Fin (h + 1)) (x : ({(2 : ℝ)} : Set ℝ)) =>
        PiTower.tetration x.1 (k.1 + 1)) P = 0 := by
    ext x
    rcases x with ⟨xv, hx⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp [P]
  have hP0 : P = 0 := hInd P hP_eval
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin (h + 1) => (3 : ℚ))) hP0
  norm_num [P] at hev

end PiTower.Staging.W7B3AllHeightTetrationAlgIndep
