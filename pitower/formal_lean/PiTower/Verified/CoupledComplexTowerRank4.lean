import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import PiTower.Verified.Defs
import PiTower.Verified.PiTranscendental
import PiTower.Verified.SixExponentials
import PiTower.Verified.SchanuelImpliesTet4
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.ObstructionTheory
import PiTower.Verified.DisjunctiveAndNesterenkoTowers
import PiTower.Verified.RealSuperRootBarrier
import PiTower.Verified.CauchyRiemannAndDim3

/-!
# Round 5 Track R5.1b: Unconditional Coupled Rank-4 Complex Exponent Lattice & Six-Exponentials Corollaries
(`PiTower.Verified.CoupledComplexTowerRank4`)

Machine-checked formalization of the Round 5 Track `R5.1b` coupled `(iπ + tower)` complex exponent
lattice, its unconditional Six-Exponentials transcendence corollaries, its conditional 4-variable
Schanuel (`Schanuel4Prop`) consequences, and O3 hypothesis-necessity witnesses:

1. **Imaginary-Extension Linear Independence (`linearIndependent_cons_mul_I_of_real`):**
   If `v : Fin n → ℝ` is `ℚ`-linearly independent in `ℝ` and `ω : ℝ` is nonzero, then
   `Fin.cons ((ω : ℂ) * Complex.I) (fun k => ((v k : ℝ) : ℂ))` is `ℚ`-linearly independent in `ℂ`.
2. **Unconditional Coupled Rank-4 Complex Exponent Lattice (`exists_fin4_linIndep_coupled_tower_logs`,
   `coupled_tower_logs_finrank_ge_four`, `coupled_pi_tower_logs_finrank_ge_four`,
   `exists_fin4_linIndep_coupled_pi_tower_logs`):**
   For every non-integer real `t > 1` (in particular `t = Real.pi` and every unique fourth
   super-root `t_N ∈ (3, 4)`), the 5-element complex tuple
   `coupledTowerLogs t = ![I * π, log t, t * log t, (t ^ t) * log t, (t ^ (t ^ t)) * log t]`
   has `ℚ`-span dimension `≥ 4` unconditionally and admits an explicit injective 4-subtuple
   `idx : Fin 4 → Fin 5` (`idx 0 = 0`) that is `ℚ`-linearly independent, while its complex
   exponentials at `t = π` are `{-1, π, ^2 π, ^3 π, ^4 π}`. Dropping `log t` still retains
   `ℚ`-rank `≥ 3` unconditionally (`exists_fin3_linIndep_coupled_nontrivial_tower_logs`).
3. **Unconditional Coupled Complex/Real Six-Exponentials Corollaries:**
   - `six_exp_coupled_pi_powers_transcendental`: at least one of
     `{e^(i π^2), e^(i π^3), e^(i π^4), π^(π^2), π^(π^3), π^(π^4)}` is transcendental over `ℚ`.
   - `five_value_coupled_euler_pi_tower_transcendental`: uniformly for every `k ≥ 1`, using
     Euler's identity `e^(i π) = -1 ∈ ℚ` to eliminate the `(0, 0)` entry, at least one of the 5
     values `{e^(i π^2), e^(i π^3), ^(k+1) π, (^(k+1) π)^π, (^(k+1) π)^(π^2)}` is transcendental
     over `ℚ` (specialized to `k = 1` and `k = 3`).
   - `coupled_rank3_tower_six_exponentials` & `coupled_rank3_pi_tower_six_exponentials`:
     applying Six Exponentials directly to the unconditional rank-3 coupled sublattice shows that
     for every irrational `t > 1` (in particular `t = π`), at least one of
     `{e^(i π t), ^2 t, ^3 t, ^4 t, (^2 t)^t, (^3 t)^t, (^4 t)^t}` is transcendental over `ℚ`.
4. **Conditional 4-Variable Schanuel Corollaries (explicit `Prop` parameter `Schanuel4Prop`,
   tagged `restatement (conditional)`):**
   - `schanuel4_implies_trdeg_pi_tower_ge_four`: `trdeg_ℚ ℚ(log π, π, ^2 π, ^3 π, ^4 π) ≥ 4`.
   - `schanuel4_implies_transcendental_tet2_pi` &
     `schanuel4_coupled_implies_not_alg_tet2_and_tet4_int`: `Schanuel4Prop` unconditionally forces
     `Transcendental ℚ (tetration Real.pi 2)` (hence rules out `IsAlgebraic ℚ (^2 π) ∧ ^4 π ∈ ℤ`).
   - `schanuel4_and_alg_tet4_implies_algIndep_log_pi_tet3`,
     `schanuel4_and_tet4_int_implies_linIndep_coupled_pi_tower_logs`,
     `schanuel4_and_alg_dep_implies_tet4_pi_not_int`, and
     `schanuel4_and_schanuelAt5_implies_tet4_pi_not_int`.
5. **O3 Hypothesis-Necessity Witnesses:**
   `o3_omega_nonzero_needed`, `o3_nonint_needed_for_rank4`,
   `o3_irrational_needed_for_coupled_six_exp`, `o3_schanuel4_linIndep_needed`, and
   `o3_tet2_alg_and_tet4_int_at_two`.
-/

namespace PiTower.CoupledComplexTowerRank4

open scoped Cardinal Polynomial

/-! ## Section 1: Imaginary-Extension Linear Independence & Finite-Span Extraction -/

/-- Compatibility bridge between `PiTower.tetration` and `PiTower.FrozenRound4.tetration`. -/
theorem tetration_eq_frozenRound4 (x : ℝ) :
    ∀ n : ℕ, PiTower.tetration x n = PiTower.FrozenRound4.tetration x n
  | 0 => rfl
  | n + 1 => by
    simp only [PiTower.tetration, PiTower.FrozenRound4.tetration, tetration_eq_frozenRound4 x n]

/-- Lifting a `ℚ`-linearly independent real family along `((· : ℝ) : ℂ)` preserves
`ℚ`-linear independence. -/
theorem linearIndependent_ofReal {n : ℕ} {v : Fin n → ℝ}
    (hv : LinearIndependent ℚ v) :
    LinearIndependent ℚ (fun k : Fin n => ((v k : ℝ) : ℂ)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  apply hv g
  have hcast : ((∑ k : Fin n, g k • v k : ℝ) : ℂ) = 0 := by
    simpa [Rat.smul_def] using hg
  exact Complex.ofReal_eq_zero.mp hcast

/-- Scaling a `ℚ`-linearly independent real family by a nonzero real constant preserves
`ℚ`-linear independence. -/
theorem linearIndependent_mul_right_real {n : ℕ} {v : Fin n → ℝ}
    (hv : LinearIndependent ℚ v) {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℚ (fun k : Fin n => v k * c) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  apply hv g
  have hmul : (∑ k : Fin n, g k • v k) * c = 0 := by
    rw [Finset.sum_mul]
    simpa [Rat.smul_def, mul_assoc] using hg
  exact (mul_eq_zero.mp hmul).resolve_right hc

/-- **Imaginary-Extension Linear Independence Lemma:**
If `v : Fin n → ℝ` is `ℚ`-linearly independent in `ℝ` and `ω : ℝ` is nonzero (`ω ≠ 0`), then
`Fin.cons ((ω : ℂ) * Complex.I) (fun k => ((v k : ℝ) : ℂ)) : Fin (n + 1) → ℂ` is `ℚ`-linearly
independent in `ℂ`. Applying `Complex.im` annihilates all real terms and forces the coefficient
of `ω * I` to be `0`, after which `Complex.re` reduces directly to `hv`. -/
theorem linearIndependent_cons_mul_I_of_real {n : ℕ} {v : Fin n → ℝ}
    (hv : LinearIndependent ℚ v) {ω : ℝ} (hω : ω ≠ 0) :
    LinearIndependent ℚ
      (Fin.cons ((ω : ℂ) * Complex.I) (fun k : Fin n => ((v k : ℝ) : ℂ))) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ, Rat.smul_def] at hg
  have hreal_cast :
      (∑ k : Fin n, (g k.succ : ℂ) * ((v k : ℝ) : ℂ)) =
        ((∑ k : Fin n, (g k.succ : ℝ) * v k : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal_cast] at hg
  have him := congrArg Complex.im hg
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.zero_im, mul_zero, zero_mul, mul_one, add_zero] at him
  have hg0 : g 0 = 0 := by
    have hR : (g 0 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hω
    exact Rat.cast_eq_zero.mp hR
  have hre := congrArg Complex.re hg
  simp only [hg0, Rat.cast_zero, zero_mul, zero_add, Complex.ofReal_re, Complex.zero_re] at hre
  have hg_tail : ∀ k : Fin n, g k.succ = 0 := hv (fun k => g k.succ) (by
    simpa [Rat.smul_def] using hre)
  intro i
  exact Fin.cases hg0 hg_tail i

/-- Commuted variant of `linearIndependent_cons_mul_I_of_real` with `Complex.I * (ω : ℂ)` in
coordinate `0`. -/
theorem linearIndependent_cons_I_mul_of_real {n : ℕ} {v : Fin n → ℝ}
    (hv : LinearIndependent ℚ v) {ω : ℝ} (hω : ω ≠ 0) :
    LinearIndependent ℚ
      (Fin.cons (Complex.I * (ω : ℂ)) (fun k : Fin n => ((v k : ℝ) : ℂ))) := by
  have h := linearIndependent_cons_mul_I_of_real hv hω
  have hfun :
      (Fin.cons ((ω : ℂ) * Complex.I) (fun k : Fin n => ((v k : ℝ) : ℂ)) : Fin (n + 1) → ℂ) =
        Fin.cons (Complex.I * (ω : ℂ)) (fun k : Fin n => ((v k : ℝ) : ℂ)) := by
    ext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp [mul_comm]
  rwa [hfun] at h

/-- Upper bound on the `ℚ`-finrank of the span of any finite family `f : Fin m → E`. -/
private theorem finrank_span_range_le {E : Type*} [AddCommGroup E] [Module ℚ E]
    {m : ℕ} (f : Fin m → E) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range f)) ≤ m := by
  classical
  calc Module.finrank ℚ (Submodule.span ℚ (Set.range f))
      ≤ (Set.range f).toFinset.card := finrank_span_le_card (Set.range f)
    _ = Fintype.card (Set.range f) := Set.toFinset_card _
    _ ≤ Fintype.card (Fin m) := Fintype.card_range_le f
    _ = m := Fintype.card_fin m

/-- General finite-span basis extraction: if a finite family `f : Fin m → E` in a `ℚ`-vector
space spans a subspace of `Module.finrank ℚ ≥ k`, then there exists an injective index map
`idx : Fin k → Fin m` whose selected subtuple `fun j => f (idx j)` is `ℚ`-linearly
independent. -/
theorem exists_inj_linearIndependent_of_le_finrank_span
    {E : Type*} [AddCommGroup E] [Module ℚ E] {m k : ℕ} (f : Fin m → E)
    (hle : k ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range f))) :
    ∃ idx : Fin k → Fin m, Function.Injective idx ∧ LinearIndependent ℚ (fun j => f (idx j)) := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range f)
  have hs_fin : s.Finite := (Set.finite_range f).subset hs_sub
  let sFin : Finset E := hs_fin.toFinset
  have hs_card_eq : sFin.card = Module.finrank ℚ (Submodule.span ℚ s) := by
    let toS : sFin → s := fun x => ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩
    have htoS_inj : Function.Injective toS := fun x y h =>
      Subtype.ext (congrArg (fun z : s => (z : E)) h)
    have hli_fin : LinearIndependent ℚ (Subtype.val : sFin → E) :=
      hs_li.comp toS htoS_inj
    have hfin := finrank_span_eq_card hli_fin
    have hrange : Set.range (Subtype.val : sFin → E) = s := by
      ext x
      simp [sFin, hs_fin.mem_toFinset]
    rw [hrange, Fintype.card_coe] at hfin
    exact hfin.symm
  have hk_le_card : k ≤ sFin.card := by
    rw [hs_card_eq, hs_span]
    exact hle
  let e : Fin k → sFin := fun j => (sFin.equivFin.symm (Fin.castLE hk_le_card j))
  have he_inj : Function.Injective e :=
    sFin.equivFin.symm.injective.comp (Fin.castLE_injective hk_le_card)
  have he_mem_range : ∀ j : Fin k, (e j : E) ∈ Set.range f := fun j =>
    hs_sub (hs_fin.mem_toFinset.mp (e j).2)
  let idx : Fin k → Fin m := fun j => Classical.choose (he_mem_range j)
  have hidx_eq : ∀ j : Fin k, f (idx j) = (e j : E) := fun j =>
    Classical.choose_spec (he_mem_range j)
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    have hval : (e a : E) = (e b : E) := by
      rw [← hidx_eq a, ← hidx_eq b, hab]
    exact he_inj (Subtype.ext hval)
  have hli_idx : LinearIndependent ℚ (fun j : Fin k => f (idx j)) := by
    let g : Fin k → s := fun j => ⟨(e j : E), hs_fin.mem_toFinset.mp (e j).2⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      have hval : (e a : E) = (e b : E) := congrArg (fun z : s => (z : E)) hab
      exact he_inj (Subtype.ext hval)
    have hcomp : LinearIndependent ℚ (fun j : Fin k => ((g j : s) : E)) :=
      hs_li.comp g hg_inj
    have hfun : (fun j : Fin k => ((g j : s) : E)) = (fun j : Fin k => f (idx j)) := by
      funext j
      exact (hidx_eq j).symm
    rwa [hfun] at hcomp
  exact ⟨idx, hidx_inj, hli_idx⟩

/-! ## Section 2: Unconditional Coupled Rank-4 Complex Exponent Lattice Theorem -/

/-- The 5-element coupled complex exponent tuple for a real base `t > 0`:
`![I * π, log t, t * log t, (t ^ t) * log t, (t ^ (t ^ t)) * log t]`. -/
noncomputable def coupledTowerLogs (t : ℝ) : Fin 5 → ℂ :=
  ![Complex.I * (Real.pi : ℂ),
    ((Real.log t : ℝ) : ℂ),
    ((t * Real.log t : ℝ) : ℂ),
    (((t ^ t) * Real.log t : ℝ) : ℂ),
    (((t ^ (t ^ t)) * Real.log t : ℝ) : ℂ)]

/-- The 4-element real tower base tuple `![1, t, t ^ t, t ^ (t ^ t)]`. -/
noncomputable def realTowerBase4 (t : ℝ) : Fin 4 → ℝ :=
  ![1, t, t ^ t, t ^ (t ^ t)]

/-- The 4-element coupled subtuple obtained by dropping `log t` (leaving `I * π` together with
the three non-trivial tower exponents `t * log t`, `(t ^ t) * log t`, `(t ^ (t ^ t)) * log t`). -/
noncomputable def coupledNonTrivialTowerLogs (t : ℝ) : Fin 4 → ℂ :=
  ![Complex.I * (Real.pi : ℂ),
    ((t * Real.log t : ℝ) : ℂ),
    (((t ^ t) * Real.log t : ℝ) : ℂ),
    (((t ^ (t ^ t)) * Real.log t : ℝ) : ℂ)]

theorem coupledTowerLogs_zero (t : ℝ) :
    coupledTowerLogs t 0 = Complex.I * (Real.pi : ℂ) := rfl

theorem coupledTowerLogs_succ (t : ℝ) (j : Fin 4) :
    coupledTowerLogs t j.succ = ((realTowerBase4 t j * Real.log t : ℝ) : ℂ) := by
  fin_cases j <;> simp [coupledTowerLogs, realTowerBase4]

theorem coupledTowerLogs_succ_tetration (t : ℝ) (j : Fin 4) :
    coupledTowerLogs t j.succ = ((tetration t j.1 * Real.log t : ℝ) : ℂ) := by
  fin_cases j <;> simp [coupledTowerLogs]

/-- General complex exponential evaluation identity for real multiples of `Real.log t`:
`Complex.exp ((u * Real.log t : ℝ) : ℂ) = ((t ^ u : ℝ) : ℂ)` for `t > 0`. -/
theorem exp_real_mul_log_eq_rpow {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Complex.exp ((u * Real.log t : ℝ) : ℂ) = ((t ^ u : ℝ) : ℂ) := by
  rw [← Complex.ofReal_exp]
  congr 1
  rw [Real.rpow_def_of_pos ht, mul_comm]

theorem exp_coupledTowerLogs_zero (t : ℝ) :
    Complex.exp (coupledTowerLogs t 0) = -1 := by
  rw [coupledTowerLogs_zero, mul_comm]
  exact Complex.exp_pi_mul_I

theorem exp_coupledTowerLogs_succ {t : ℝ} (ht : 0 < t) (j : Fin 4) :
    Complex.exp (coupledTowerLogs t j.succ) = ((tetration t (j.1 + 1) : ℝ) : ℂ) := by
  rw [coupledTowerLogs_succ_tetration, exp_real_mul_log_eq_rpow ht]
  rfl

/-- Explicit all-5 exponential values of `coupledTowerLogs t` for any `t > 0`:
`{-1, t, ^2 t, ^3 t, ^4 t}`. -/
theorem coupled_tower_exponentials {t : ℝ} (ht : 0 < t) :
    Complex.exp (coupledTowerLogs t 0) = -1 ∧
    Complex.exp (coupledTowerLogs t 1) = (t : ℂ) ∧
    Complex.exp (coupledTowerLogs t 2) = ((tetration t 2 : ℝ) : ℂ) ∧
    Complex.exp (coupledTowerLogs t 3) = ((tetration t 3 : ℝ) : ℂ) ∧
    Complex.exp (coupledTowerLogs t 4) = ((tetration t 4 : ℝ) : ℂ) := by
  refine ⟨exp_coupledTowerLogs_zero t, ?_, ?_, ?_, ?_⟩
  · simpa [tetration_one] using exp_coupledTowerLogs_succ ht 0
  · exact exp_coupledTowerLogs_succ ht 1
  · exact exp_coupledTowerLogs_succ ht 2
  · exact exp_coupledTowerLogs_succ ht 3

/-- Explicit all-5 exponential values of `coupledTowerLogs Real.pi`:
`{-1, π, ^2 π, ^3 π, ^4 π}`. -/
theorem coupled_pi_tower_exponentials :
    Complex.exp (coupledTowerLogs Real.pi 0) = -1 ∧
    Complex.exp (coupledTowerLogs Real.pi 1) = (Real.pi : ℂ) ∧
    Complex.exp (coupledTowerLogs Real.pi 2) = ((tetration Real.pi 2 : ℝ) : ℂ) ∧
    Complex.exp (coupledTowerLogs Real.pi 3) = ((tetration Real.pi 3 : ℝ) : ℂ) ∧
    Complex.exp (coupledTowerLogs Real.pi 4) = ((tetration Real.pi 4 : ℝ) : ℂ) :=
  coupled_tower_exponentials Real.pi_pos

/-- Exact range identification connecting `realTowerBase4 t` to `CauchyRiemannAndDim3`'s set. -/
private theorem range_realTowerBase4_eq (t : ℝ) :
    Set.range (realTowerBase4 t) =
      ({1, t, PiTower.FrozenRound4.tetration t 2,
        PiTower.FrozenRound4.tetration t 3} : Set ℝ) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; rfl
    · right; left; rfl
    · right; right; left
      rw [← tetration_eq_frozenRound4, tetration_two]; rfl
    · right; right; right
      rw [← tetration_eq_frozenRound4, tetration_three]; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, by rw [← tetration_eq_frozenRound4, tetration_two]; rfl⟩
    · exact ⟨3, by rw [← tetration_eq_frozenRound4, tetration_three]; rfl⟩

/-- **Unconditional Coupled Rank-4 Complex Exponent Theorem (strengthened with `idx 0 = 0`):**
For every non-integer real `t > 1`, there exists an injective index map `idx : Fin 4 → Fin 5`
with `idx 0 = 0` (always retaining `Complex.I * Real.pi`) such that the 4 selected complex
exponents `fun k => coupledTowerLogs t (idx k)` are `ℚ`-linearly independent in `ℂ`. -/
theorem exists_fin4_linIndep_coupled_tower_logs_with_zero {t : ℝ} (ht1 : 1 < t)
    (ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ)) :
    ∃ idx : Fin 4 → Fin 5,
      Function.Injective idx ∧ idx 0 = 0 ∧
        LinearIndependent ℚ (fun k : Fin 4 => coupledTowerLogs t (idx k)) := by
  have hdim3 : 3 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (realTowerBase4 t))) := by
    rw [range_realTowerBase4_eq]
    exact PiTower.CauchyRiemannAndDim3.dim_span_superroot_ge_three ht1 ht_nonint
  obtain ⟨idx3, hidx3_inj, hidx3_li⟩ :=
    exists_inj_linearIndependent_of_le_finrank_span (realTowerBase4 t) hdim3
  have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hscaled_li : LinearIndependent ℚ (fun k : Fin 3 => realTowerBase4 t (idx3 k) * Real.log t) :=
    linearIndependent_mul_right_real hidx3_li hlog_ne
  have hcons_li :
      LinearIndependent ℚ
        (Fin.cons (Complex.I * (Real.pi : ℂ))
          (fun k : Fin 3 => ((realTowerBase4 t (idx3 k) * Real.log t : ℝ) : ℂ))) :=
    linearIndependent_cons_I_mul_of_real hscaled_li Real.pi_ne_zero
  let idx : Fin 4 → Fin 5 := Fin.cons 0 (fun k : Fin 3 => (idx3 k).succ)
  have hidx_inj : Function.Injective idx := by
    intro a b
    revert b
    refine Fin.cases ?_ ?_ a
    · intro b
      refine Fin.cases (fun _ => rfl) (fun j h => ?_) b
      simp only [idx, Fin.cons_zero, Fin.cons_succ] at h
      exact absurd h.symm (Fin.succ_ne_zero _)
    · intro i b
      refine Fin.cases (fun h => ?_) (fun j h => ?_) b
      · simp only [idx, Fin.cons_zero, Fin.cons_succ] at h
        exact absurd h (Fin.succ_ne_zero _)
      · simp only [idx, Fin.cons_succ] at h
        exact congrArg Fin.succ (hidx3_inj (Fin.succ_injective _ h))
  have hfun_eq :
      Fin.cons (Complex.I * (Real.pi : ℂ))
          (fun k : Fin 3 => ((realTowerBase4 t (idx3 k) * Real.log t : ℝ) : ℂ)) =
        (fun k : Fin 4 => coupledTowerLogs t (idx k)) := by
    ext k
    refine Fin.cases ?_ ?_ k
    · simp [idx, coupledTowerLogs_zero]
    · intro j
      simp [idx, coupledTowerLogs_succ]
  rw [hfun_eq] at hcons_li
  exact ⟨idx, hidx_inj, rfl, hcons_li⟩

/-- **Unconditional Coupled Rank-4 Complex Exponent Theorem:**
For every non-integer real `t > 1`, there exists an injective `idx : Fin 4 → Fin 5` such that
`fun k => coupledTowerLogs t (idx k)` is `ℚ`-linearly independent in `ℂ`. -/
theorem exists_fin4_linIndep_coupled_tower_logs {t : ℝ} (ht1 : 1 < t)
    (ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ)) :
    ∃ idx : Fin 4 → Fin 5,
      Function.Injective idx ∧
        LinearIndependent ℚ (fun k : Fin 4 => coupledTowerLogs t (idx k)) := by
  obtain ⟨idx, hinj, _, hli⟩ := exists_fin4_linIndep_coupled_tower_logs_with_zero ht1 ht_nonint
  exact ⟨idx, hinj, hli⟩

/-- **Unconditional Coupled Rank-4 Dimension Lower Bound:**
For every non-integer real `t > 1`, the `ℚ`-subspace spanned by the 5 complex numbers
`coupledTowerLogs t` has `Module.finrank ℚ ≥ 4`. -/
theorem coupled_tower_logs_finrank_ge_four {t : ℝ} (ht1 : 1 < t)
    (ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ)) :
    4 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (coupledTowerLogs t))) := by
  obtain ⟨idx, _, hli⟩ := exists_fin4_linIndep_coupled_tower_logs ht1 ht_nonint
  have hfin_whole : FiniteDimensional ℚ (Submodule.span ℚ (Set.range (coupledTowerLogs t))) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have hsub :
      Submodule.span ℚ (Set.range (fun k : Fin 4 => coupledTowerLogs t (idx k))) ≤
        Submodule.span ℚ (Set.range (coupledTowerLogs t)) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨idx k, rfl⟩
  have hcard :
      Module.finrank ℚ (Submodule.span ℚ (Set.range (fun k : Fin 4 => coupledTowerLogs t (idx k)))) =
        4 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  rw [← hcard]
  exact Submodule.finrank_mono hsub

/-- `Real.pi` is not an integer (`3 < π < 4`). -/
theorem pi_not_int : ¬ ∃ m : ℤ, Real.pi = (m : ℝ) := by
  rintro ⟨m, hm⟩
  have h3 : (3 : ℤ) < m := by
    have : (3 : ℝ) < (m : ℝ) := hm ▸ Real.pi_gt_three
    exact_mod_cast this
  have h4 : m < (4 : ℤ) := by
    have : (m : ℝ) < (4 : ℝ) := hm ▸ Real.pi_lt_four
    exact_mod_cast this
  omega

/-- **Unconditional Coupled Rank-4 `π`-Tower Dimension Theorem:**
The 5 complex numbers `{I * π, log π, π * log π, (π ^ π) * log π, (^3 π) * log π}` span a
`ℚ`-subspace of `ℂ` of dimension at least `4` unconditionally. -/
theorem coupled_pi_tower_logs_finrank_ge_four :
    4 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (coupledTowerLogs Real.pi))) :=
  coupled_tower_logs_finrank_ge_four PiTower.one_lt_pi pi_not_int

/-- **Unconditional Coupled Rank-4 `π`-Tower Explicit 4-Tuple Theorem:**
Among the 5 complex numbers `coupledTowerLogs Real.pi`, there exists an injective
`idx : Fin 4 → Fin 5` whose selected 4 complex numbers are `ℚ`-linearly independent in `ℂ`. -/
theorem exists_fin4_linIndep_coupled_pi_tower_logs :
    ∃ idx : Fin 4 → Fin 5,
      Function.Injective idx ∧
        LinearIndependent ℚ (fun k : Fin 4 => coupledTowerLogs Real.pi (idx k)) :=
  exists_fin4_linIndep_coupled_tower_logs PiTower.one_lt_pi pi_not_int

/-- Strengthened `π`-specialization retaining `idx 0 = 0` (`I * π`). -/
theorem exists_fin4_linIndep_coupled_pi_tower_logs_with_zero :
    ∃ idx : Fin 4 → Fin 5,
      Function.Injective idx ∧ idx 0 = 0 ∧
        LinearIndependent ℚ (fun k : Fin 4 => coupledTowerLogs Real.pi (idx k)) :=
  exists_fin4_linIndep_coupled_tower_logs_with_zero PiTower.one_lt_pi pi_not_int

/-- **Unconditional Coupled Rank-4 Theorem for Every Fourth Super-Root `t_N ∈ (3, 4)`:**
For every integer `N` strictly between `tetration 3 4` and `tetration 4 4`, the unique fourth
super-root `t ∈ (3, 4)` solving `tetration t 4 = N` satisfies the full rank-4 coupled complex
exponent bound. -/
theorem exists_fin4_linIndep_coupled_superroot_logs (N : ℤ)
    (h3 : tetration 3 4 < (N : ℝ)) (h4 : (N : ℝ) < tetration 4 4) :
    ∃ t : ℝ, 3 < t ∧ t < 4 ∧ tetration t 4 = (N : ℝ) ∧
      4 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (coupledTowerLogs t))) ∧
      ∃ idx : Fin 4 → Fin 5,
        Function.Injective idx ∧
          LinearIndependent ℚ (fun k : Fin 4 => coupledTowerLogs t (idx k)) := by
  have h3' : PiTower.FrozenRound4.tetration 3 4 < (N : ℝ) := by
    rwa [← tetration_eq_frozenRound4]
  have h4' : (N : ℝ) < PiTower.FrozenRound4.tetration 4 4 := by
    rwa [← tetration_eq_frozenRound4]
  obtain ⟨t, ⟨ht3, ht4, htet⟩, _⟩ :=
    PiTower.RealSuperRootBarrier.existsUnique_superroot_in_three_four N h3' h4'
  have htet' : tetration t 4 = (N : ℝ) := by
    rwa [tetration_eq_frozenRound4]
  have ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ) := by
    rintro ⟨m, rfl⟩
    have hm3 : (3 : ℤ) < m := by exact_mod_cast ht3
    have hm4 : m < (4 : ℤ) := by exact_mod_cast ht4
    omega
  exact ⟨t, ht3, ht4, htet',
    coupled_tower_logs_finrank_ge_four (by linarith) ht_nonint,
    exists_fin4_linIndep_coupled_tower_logs (by linarith) ht_nonint⟩

/-- **Unconditional Rank-3 Non-Trivial Coupled Sublattice:**
Dropping `log t` from `coupledTowerLogs t` drops the `ℚ`-rank by at most `1`, so the remaining
4 complex numbers `coupledNonTrivialTowerLogs t = ![I * π, t * log t, (t ^ t) * log t,
(t ^ (t ^ t)) * log t]` ALWAYS contain an injective 3-element `ℚ`-linearly independent subtuple
with `idx 0 = 0` (`I * π`). -/
theorem exists_fin3_linIndep_coupled_nontrivial_tower_logs {t : ℝ} (ht1 : 1 < t)
    (ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ)) :
    ∃ idx : Fin 3 → Fin 4,
      Function.Injective idx ∧ idx 0 = 0 ∧
        LinearIndependent ℚ (fun k : Fin 3 => coupledNonTrivialTowerLogs t (idx k)) := by
  let v3 : Fin 3 → ℝ := ![t, t ^ t, t ^ (t ^ t)]
  have hdim_v3 : 2 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range v3)) := by
    have hdim4 : 3 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (realTowerBase4 t))) := by
      rw [range_realTowerBase4_eq]
      exact PiTower.CauchyRiemannAndDim3.dim_span_superroot_ge_three ht1 ht_nonint
    let S1 : Submodule ℚ ℝ := Submodule.span ℚ (Set.range (fun _ : Fin 1 => (1 : ℝ)))
    let S3 : Submodule ℚ ℝ := Submodule.span ℚ (Set.range v3)
    have hspan_le :
        Submodule.span ℚ (Set.range (realTowerBase4 t)) ≤ S1 ⊔ S3 := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨2, rfl⟩)
    have hfd1 : FiniteDimensional ℚ S1 :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    have hfd3 : FiniteDimensional ℚ S3 :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    have hmono :
        Module.finrank ℚ (Submodule.span ℚ (Set.range (realTowerBase4 t))) ≤
          Module.finrank ℚ ↥(S1 ⊔ S3) :=
      Submodule.finrank_mono hspan_le
    have hsup_le :
        Module.finrank ℚ ↥(S1 ⊔ S3) ≤ Module.finrank ℚ S1 + Module.finrank ℚ S3 :=
      Submodule.finrank_add_le_finrank_add_finrank S1 S3
    have h1_le : Module.finrank ℚ S1 ≤ 1 :=
      finrank_span_range_le (fun _ : Fin 1 => (1 : ℝ))
    have hS3_eq : Module.finrank ℚ S3 = Module.finrank ℚ (Submodule.span ℚ (Set.range v3)) := rfl
    omega
  obtain ⟨idx2, hidx2_inj, hidx2_li⟩ :=
    exists_inj_linearIndependent_of_le_finrank_span v3 hdim_v3
  have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hscaled_li : LinearIndependent ℚ (fun k : Fin 2 => v3 (idx2 k) * Real.log t) :=
    linearIndependent_mul_right_real hidx2_li hlog_ne
  have hcons_li :
      LinearIndependent ℚ
        (Fin.cons (Complex.I * (Real.pi : ℂ))
          (fun k : Fin 2 => ((v3 (idx2 k) * Real.log t : ℝ) : ℂ))) :=
    linearIndependent_cons_I_mul_of_real hscaled_li Real.pi_ne_zero
  let idx : Fin 3 → Fin 4 := Fin.cons 0 (fun k : Fin 2 => (idx2 k).succ)
  have hidx_inj : Function.Injective idx := by
    intro a b
    revert b
    refine Fin.cases ?_ ?_ a
    · intro b
      refine Fin.cases (fun _ => rfl) (fun j h => ?_) b
      simp only [idx, Fin.cons_zero, Fin.cons_succ] at h
      exact absurd h.symm (Fin.succ_ne_zero _)
    · intro i b
      refine Fin.cases (fun h => ?_) (fun j h => ?_) b
      · simp only [idx, Fin.cons_zero, Fin.cons_succ] at h
        exact absurd h (Fin.succ_ne_zero _)
      · simp only [idx, Fin.cons_succ] at h
        exact congrArg Fin.succ (hidx2_inj (Fin.succ_injective _ h))
  have hfun_eq :
      Fin.cons (Complex.I * (Real.pi : ℂ))
          (fun k : Fin 2 => ((v3 (idx2 k) * Real.log t : ℝ) : ℂ)) =
        (fun k : Fin 3 => coupledNonTrivialTowerLogs t (idx k)) := by
    ext k
    refine Fin.cases ?_ ?_ k
    · rfl
    · intro j
      simp only [idx, Fin.cons_succ]
      generalize idx2 j = r
      fin_cases r <;> simp [v3, coupledNonTrivialTowerLogs]
  rw [hfun_eq] at hcons_li
  exact ⟨idx, hidx_inj, rfl, hcons_li⟩

/-! ## Section 3: Unconditional Coupled Complex/Real Six-Exponentials Corollaries -/

/-- Helper: `![1, π, π ^ 2]` is `ℚ`-linearly independent in `ℝ` (from `PiTower.transcendental_pi`). -/
theorem linIndep_one_pi_pi_sq :
    LinearIndependent ℚ ![(1 : ℝ), Real.pi, Real.pi ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℝ) + (g 1 : ℝ) * Real.pi + (g 2 : ℝ) * Real.pi ^ 2 = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  let P : ℚ[X] :=
    Polynomial.C (g 0) + Polynomial.C (g 1) * Polynomial.X +
      Polynomial.C (g 2) * Polynomial.X ^ 2
  have hP_eval : Polynomial.aeval Real.pi P = 0 := by
    simpa [P, eq_ratCast] using hsum
  have hP_zero : P = 0 := by
    by_contra hP_ne
    exact PiTower.transcendental_pi ⟨P, hP_ne, hP_eval⟩
  have hg0 : g 0 = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hP_zero
    simp [P, Polynomial.coeff_X_pow] at hc
    exact hc
  have hg1 : g 1 = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 1) hP_zero
    simp [P, Polynomial.coeff_X_pow] at hc
    exact hc
  have hg2 : g 2 = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 2) hP_zero
    simp [P, Polynomial.coeff_X_pow] at hc
    exact hc
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- Helper: `![π, π ^ 2, π ^ 3]` is `ℚ`-linearly independent in `ℝ`. -/
theorem linIndep_pi_pi_sq_pi_cube :
    LinearIndependent ℚ ![Real.pi, Real.pi ^ 2, Real.pi ^ 3] := by
  have hmul := linearIndependent_mul_right_real linIndep_one_pi_pi_sq Real.pi_ne_zero
  have heq : (fun i : Fin 3 => ![(1 : ℝ), Real.pi, Real.pi ^ 2] i * Real.pi) =
      ![Real.pi, Real.pi ^ 2, Real.pi ^ 3] := by
    ext i
    fin_cases i <;> simp [pow_succ]
  rwa [heq] at hmul

/-- Helper: for any nonzero real `r`, `![I * π, (r : ℂ)]` is `ℚ`-linearly independent in `ℂ`. -/
theorem linIndep_I_pi_ofReal {r : ℝ} (hr : r ≠ 0) :
    LinearIndependent ℚ ![Complex.I * (Real.pi : ℂ), (r : ℂ)] := by
  have hv : LinearIndependent ℚ ![r] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : (g 0 : ℝ) * r = 0 := by simpa [Rat.smul_def] using hg
    have hg0 : g 0 = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hr)
    intro i
    fin_cases i
    exact hg0
  have hcons := linearIndependent_cons_I_mul_of_real hv Real.pi_ne_zero
  have heq :
      Fin.cons (Complex.I * (Real.pi : ℂ)) (fun k : Fin 1 => ((![r] k : ℝ) : ℂ)) =
        ![Complex.I * (Real.pi : ℂ), (r : ℂ)] := by
    ext i
    fin_cases i <;> rfl
  rwa [heq] at hcons

/-- Helper: `-1 : ℂ` is algebraic over `ℚ`. -/
private theorem isAlgebraic_neg_one_complex : IsAlgebraic ℚ (-1 : ℂ) := by
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ))

/-- Helper: `![(1 : ℂ), (t : ℂ)]` is `ℚ`-linearly independent for any irrational real `t`. -/
private theorem linIndep_one_ofReal_of_irrational {t : ℝ} (ht : Irrational t) :
    LinearIndependent ℚ ![(1 : ℂ), (t : ℂ)] := by
  have hR : LinearIndependent ℚ ![(1 : ℝ), t] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * t = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
      apply ht
      refine ⟨-g 0 / g 1, ?_⟩
      push_cast
      field_simp [h1R]
      linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact Rat.cast_eq_zero.mp hsum
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hC := linearIndependent_ofReal hR
  have heq : (fun k : Fin 2 => ((![(1 : ℝ), t] k : ℝ) : ℂ)) = ![(1 : ℂ), (t : ℂ)] := by
    ext i
    fin_cases i <;> simp
  rwa [heq] at hC

/-- **Unconditional Coupled Complex Six-Exponentials Corollary #1:**
Applying `SixExponentials.t1_4a` to `x = ![I * π, (π * log π : ℂ)]` and
`y = ![(π : ℂ), (π ^ 2 : ℂ), (π ^ 3 : ℂ)]`, at least one of the 6 open complex/real numbers
`e^(i π^2)`, `e^(i π^3)`, `e^(i π^4)`, `π ^ (π ^ 2)`, `π ^ (π ^ 3)`, `π ^ (π ^ 4)` is
transcendental over `ℚ`. -/
theorem six_exp_coupled_pi_powers_transcendental :
    Transcendental ℚ (Complex.exp (Complex.I * ((Real.pi ^ 2 : ℝ) : ℂ))) ∨
    Transcendental ℚ (Complex.exp (Complex.I * ((Real.pi ^ 3 : ℝ) : ℂ))) ∨
    Transcendental ℚ (Complex.exp (Complex.I * ((Real.pi ^ 4 : ℝ) : ℂ))) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 4)) := by
  have hx : LinearIndependent ℚ ![Complex.I * (Real.pi : ℂ), ((Real.pi * Real.log Real.pi : ℝ) : ℂ)] :=
    linIndep_I_pi_ofReal (mul_ne_zero Real.pi_ne_zero PiTower.log_pi_ne_zero)
  have hy : LinearIndependent ℚ
      (fun j : Fin 3 => ((![Real.pi, Real.pi ^ 2, Real.pi ^ 3] j : ℝ) : ℂ)) :=
    linearIndependent_ofReal linIndep_pi_pi_sq_pi_cube
  obtain ⟨i, j, htrans⟩ := PiTower.SixExponentials.t1_4a _ _ hx hy
  fin_cases i <;> fin_cases j
  · left
    change Transcendental ℚ (Complex.exp (Complex.I * (Real.pi : ℂ) * (Real.pi : ℂ))) at htrans
    have harg : Complex.I * (Real.pi : ℂ) * (Real.pi : ℂ) =
        Complex.I * ((Real.pi ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rwa [harg] at htrans
  · right; left
    change Transcendental ℚ
      (Complex.exp (Complex.I * (Real.pi : ℂ) * ((Real.pi ^ 2 : ℝ) : ℂ))) at htrans
    have harg : Complex.I * (Real.pi : ℂ) * ((Real.pi ^ 2 : ℝ) : ℂ) =
        Complex.I * ((Real.pi ^ 3 : ℝ) : ℂ) := by
      push_cast; ring
    rwa [harg] at htrans
  · right; right; left
    change Transcendental ℚ
      (Complex.exp (Complex.I * (Real.pi : ℂ) * ((Real.pi ^ 3 : ℝ) : ℂ))) at htrans
    have harg : Complex.I * (Real.pi : ℂ) * ((Real.pi ^ 3 : ℝ) : ℂ) =
        Complex.I * ((Real.pi ^ 4 : ℝ) : ℂ) := by
      push_cast; ring
    rwa [harg] at htrans
  · right; right; right; left
    change Transcendental ℚ
      (Complex.exp (((Real.pi * Real.log Real.pi : ℝ) : ℂ) * (Real.pi : ℂ))) at htrans
    have harg : ((Real.pi * Real.log Real.pi : ℝ) : ℂ) * (Real.pi : ℂ) =
        (((Real.pi ^ 2) * Real.log Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, exp_real_mul_log_eq_rpow Real.pi_pos] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right; right; right; right; left
    change Transcendental ℚ
      (Complex.exp (((Real.pi * Real.log Real.pi : ℝ) : ℂ) * ((Real.pi ^ 2 : ℝ) : ℂ))) at htrans
    have harg : ((Real.pi * Real.log Real.pi : ℝ) : ℂ) * ((Real.pi ^ 2 : ℝ) : ℂ) =
        (((Real.pi ^ 3) * Real.log Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, exp_real_mul_log_eq_rpow Real.pi_pos] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right; right; right; right; right
    change Transcendental ℚ
      (Complex.exp (((Real.pi * Real.log Real.pi : ℝ) : ℂ) * ((Real.pi ^ 3 : ℝ) : ℂ))) at htrans
    have harg : ((Real.pi * Real.log Real.pi : ℝ) : ℂ) * ((Real.pi ^ 3 : ℝ) : ℂ) =
        (((Real.pi ^ 4) * Real.log Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, exp_real_mul_log_eq_rpow Real.pi_pos] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-- **Unconditional Coupled Complex Six-Exponentials Corollary #2 (Uniform in `k ≥ 1`, Euler Collapse):**
Using `x = ![I * π, (tetration π k * log π : ℂ)]` and `y = ![(1 : ℂ), (π : ℂ), (π ^ 2 : ℂ)]`,
Euler's identity `Complex.exp (I * π * 1) = -1 ∈ ℚ` eliminates the `(0, 0)` entry, yielding for
every `k ≥ 1` a **5-value** unconditional transcendence disjunction of genuinely open numbers:
at least one of `e^(i π^2)`, `e^(i π^3)`, `^(k+1) π`, `(^(k+1) π)^π`, `(^(k+1) π)^(π^2)` is
transcendental over `ℚ`. -/
theorem five_value_coupled_euler_pi_tower_transcendental (k : ℕ) (_hk : 1 ≤ k) :
    Transcendental ℚ (Complex.exp (Complex.I * ((Real.pi ^ 2 : ℝ) : ℂ))) ∨
    Transcendental ℚ (Complex.exp (Complex.I * ((Real.pi ^ 3 : ℝ) : ℂ))) ∨
    Transcendental ℚ (tetration Real.pi (k + 1)) ∨
    Transcendental ℚ ((tetration Real.pi (k + 1)) ^ Real.pi) ∨
    Transcendental ℚ ((tetration Real.pi (k + 1)) ^ (Real.pi ^ 2)) := by
  have hx :
      LinearIndependent ℚ
        ![Complex.I * (Real.pi : ℂ), ((tetration Real.pi k * Real.log Real.pi : ℝ) : ℂ)] :=
    linIndep_I_pi_ofReal (mul_ne_zero (tetration_pi_pos k).ne' PiTower.log_pi_ne_zero)
  have hy : LinearIndependent ℚ
      (fun j : Fin 3 => ((![(1 : ℝ), Real.pi, Real.pi ^ 2] j : ℝ) : ℂ)) :=
    linearIndependent_ofReal linIndep_one_pi_pi_sq
  obtain ⟨i, j, htrans⟩ := PiTower.SixExponentials.t1_4a _ _ hx hy
  fin_cases i <;> fin_cases j
  · -- `(0, 0)`: `exp (I * π * 1) = -1`, which is algebraic over `ℚ`.
    change Transcendental ℚ (Complex.exp (Complex.I * (Real.pi : ℂ) * ((1 : ℝ) : ℂ))) at htrans
    rw [Complex.ofReal_one, mul_one, mul_comm, Complex.exp_pi_mul_I] at htrans
    exact False.elim (htrans isAlgebraic_neg_one_complex)
  · -- `(0, 1)`: `e^(i π^2)`.
    left
    change Transcendental ℚ (Complex.exp (Complex.I * (Real.pi : ℂ) * (Real.pi : ℂ))) at htrans
    have harg : Complex.I * (Real.pi : ℂ) * (Real.pi : ℂ) =
        Complex.I * ((Real.pi ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rwa [harg] at htrans
  · -- `(0, 2)`: `e^(i π^3)`.
    right; left
    change Transcendental ℚ
      (Complex.exp (Complex.I * (Real.pi : ℂ) * ((Real.pi ^ 2 : ℝ) : ℂ))) at htrans
    have harg : Complex.I * (Real.pi : ℂ) * ((Real.pi ^ 2 : ℝ) : ℂ) =
        Complex.I * ((Real.pi ^ 3 : ℝ) : ℂ) := by
      push_cast; ring
    rwa [harg] at htrans
  · -- `(1, 0)`: `^(k+1) π`.
    right; right; left
    change Transcendental ℚ
      (Complex.exp (((tetration Real.pi k * Real.log Real.pi : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) at htrans
    rw [Complex.ofReal_one, mul_one, exp_real_mul_log_eq_rpow Real.pi_pos] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `(1, 1)`: `(^(k+1) π)^π`.
    right; right; right; left
    change Transcendental ℚ
      (Complex.exp (((tetration Real.pi k * Real.log Real.pi : ℝ) : ℂ) * (Real.pi : ℂ))) at htrans
    have harg : ((tetration Real.pi k * Real.log Real.pi : ℝ) : ℂ) * (Real.pi : ℂ) =
        (((tetration Real.pi k * Real.pi) * Real.log Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, exp_real_mul_log_eq_rpow Real.pi_pos, Real.rpow_mul Real.pi_pos.le] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `(1, 2)`: `(^(k+1) π)^(π^2)`.
    right; right; right; right
    change Transcendental ℚ
      (Complex.exp
        (((tetration Real.pi k * Real.log Real.pi : ℝ) : ℂ) * ((Real.pi ^ 2 : ℝ) : ℂ))) at htrans
    have harg : ((tetration Real.pi k * Real.log Real.pi : ℝ) : ℂ) * ((Real.pi ^ 2 : ℝ) : ℂ) =
        (((tetration Real.pi k * Real.pi ^ 2) * Real.log Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, exp_real_mul_log_eq_rpow Real.pi_pos, Real.rpow_mul Real.pi_pos.le] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-- Specialization `k = 1` of `five_value_coupled_euler_pi_tower_transcendental`:
at least one of `e^(i π^2)`, `e^(i π^3)`, `^2 π`, `π^(π^2)`, `π^(π^3)` is transcendental. -/
theorem five_value_coupled_euler_tet2_transcendental :
    Transcendental ℚ (Complex.exp (Complex.I * ((Real.pi ^ 2 : ℝ) : ℂ))) ∨
    Transcendental ℚ (Complex.exp (Complex.I * ((Real.pi ^ 3 : ℝ) : ℂ))) ∨
    Transcendental ℚ (tetration Real.pi 2) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) := by
  have h := five_value_coupled_euler_pi_tower_transcendental 1 le_rfl
  have h1 : (tetration Real.pi 2) ^ Real.pi = Real.pi ^ (Real.pi ^ 2) := by
    rw [tetration_two, ← Real.rpow_mul Real.pi_pos.le, pow_two]
  have h2 : (tetration Real.pi 2) ^ (Real.pi ^ 2) = Real.pi ^ (Real.pi ^ 3) := by
    rw [tetration_two, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  simpa only [h1, h2] using h

/-- Specialization `k = 3` of `five_value_coupled_euler_pi_tower_transcendental`:
at least one of `e^(i π^2)`, `e^(i π^3)`, `^4 π`, `(^4 π)^π`, `(^4 π)^(π^2)` is transcendental. -/
theorem five_value_coupled_euler_tet4_transcendental :
    Transcendental ℚ (Complex.exp (Complex.I * ((Real.pi ^ 2 : ℝ) : ℂ))) ∨
    Transcendental ℚ (Complex.exp (Complex.I * ((Real.pi ^ 3 : ℝ) : ℂ))) ∨
    Transcendental ℚ (tetration Real.pi 4) ∨
    Transcendental ℚ ((tetration Real.pi 4) ^ Real.pi) ∨
    Transcendental ℚ ((tetration Real.pi 4) ^ (Real.pi ^ 2)) :=
  five_value_coupled_euler_pi_tower_transcendental 3 (by decide)

/-- **Unconditional Coupled Complex Six-Exponentials Corollary #3 (Direct Rank-3 Coupled Lattice):**
Applying `SixExponentials.t1_4a` to `x = ![(1 : ℂ), (t : ℂ)]` and the unconditional rank-3
coupled sublattice `exists_fin3_linIndep_coupled_nontrivial_tower_logs` (again eliminating
`exp(I * π) = -1 ∈ ℚ`), for every irrational real `t > 1`, at least one of the 7 numbers
`e^(i π t)`, `^2 t`, `^3 t`, `^4 t`, `(^2 t)^t`, `(^3 t)^t`, `(^4 t)^t` is transcendental over `ℚ`. -/
theorem coupled_rank3_tower_six_exponentials {t : ℝ} (ht1 : 1 < t) (ht_irr : Irrational t) :
    Transcendental ℚ (Complex.exp (Complex.I * ((Real.pi * t : ℝ) : ℂ))) ∨
    Transcendental ℚ (tetration t 2) ∨
    Transcendental ℚ (tetration t 3) ∨
    Transcendental ℚ (tetration t 4) ∨
    Transcendental ℚ ((tetration t 2) ^ t) ∨
    Transcendental ℚ ((tetration t 3) ^ t) ∨
    Transcendental ℚ ((tetration t 4) ^ t) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ) := by
    rintro ⟨m, hm⟩
    exact ht_irr ⟨(m : ℚ), by simpa using hm.symm⟩
  obtain ⟨idx, _, _, hidx_li⟩ :=
    exists_fin3_linIndep_coupled_nontrivial_tower_logs ht1 ht_nonint
  have hx := linIndep_one_ofReal_of_irrational ht_irr
  obtain ⟨i, j, htrans⟩ := PiTower.SixExponentials.t1_4a _ _ hx hidx_li
  generalize idx j = r at htrans
  fin_cases i <;> fin_cases r
  · -- `x = 1, y = I * π`: `exp (1 * (I * π)) = -1`, algebraic.
    change Transcendental ℚ (Complex.exp ((1 : ℂ) * (Complex.I * (Real.pi : ℂ)))) at htrans
    rw [one_mul, mul_comm, Complex.exp_pi_mul_I] at htrans
    exact False.elim (htrans isAlgebraic_neg_one_complex)
  · -- `x = 1, y = t * log t`: `^2 t`.
    right; left
    change Transcendental ℚ (Complex.exp ((1 : ℂ) * ((t * Real.log t : ℝ) : ℂ))) at htrans
    rw [one_mul, exp_real_mul_log_eq_rpow ht0, ← tetration_two] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `x = 1, y = (t ^ t) * log t`: `^3 t`.
    right; right; left
    change Transcendental ℚ (Complex.exp ((1 : ℂ) * (((t ^ t) * Real.log t : ℝ) : ℂ))) at htrans
    rw [one_mul, exp_real_mul_log_eq_rpow ht0, ← tetration_three] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `x = 1, y = (t ^ (t ^ t)) * log t`: `^4 t`.
    right; right; right; left
    change Transcendental ℚ
      (Complex.exp ((1 : ℂ) * (((t ^ (t ^ t)) * Real.log t : ℝ) : ℂ))) at htrans
    rw [one_mul, exp_real_mul_log_eq_rpow ht0, ← tetration_four] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `x = t, y = I * π`: `e^(i π t)`.
    left
    change Transcendental ℚ (Complex.exp ((t : ℂ) * (Complex.I * (Real.pi : ℂ)))) at htrans
    have harg : (t : ℂ) * (Complex.I * (Real.pi : ℂ)) =
        Complex.I * ((Real.pi * t : ℝ) : ℂ) := by
      push_cast; ring
    rwa [harg] at htrans
  · -- `x = t, y = t * log t`: `(^2 t)^t`.
    right; right; right; right; left
    change Transcendental ℚ (Complex.exp ((t : ℂ) * ((t * Real.log t : ℝ) : ℂ))) at htrans
    have harg : (t : ℂ) * ((t * Real.log t : ℝ) : ℂ) = (((t * t) * Real.log t : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, exp_real_mul_log_eq_rpow ht0, Real.rpow_mul ht0.le, ← tetration_two] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `x = t, y = (t ^ t) * log t`: `(^3 t)^t`.
    right; right; right; right; right; left
    change Transcendental ℚ
      (Complex.exp ((t : ℂ) * (((t ^ t) * Real.log t : ℝ) : ℂ))) at htrans
    have harg : (t : ℂ) * (((t ^ t) * Real.log t : ℝ) : ℂ) =
        ((((t ^ t) * t) * Real.log t : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, exp_real_mul_log_eq_rpow ht0, Real.rpow_mul ht0.le, ← tetration_three] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `x = t, y = (t ^ (t ^ t)) * log t`: `(^4 t)^t`.
    right; right; right; right; right; right
    change Transcendental ℚ
      (Complex.exp ((t : ℂ) * (((t ^ (t ^ t)) * Real.log t : ℝ) : ℂ))) at htrans
    have harg : (t : ℂ) * (((t ^ (t ^ t)) * Real.log t : ℝ) : ℂ) =
        ((((t ^ (t ^ t)) * t) * Real.log t : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, exp_real_mul_log_eq_rpow ht0, Real.rpow_mul ht0.le, ← tetration_four] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-- Specialization of `coupled_rank3_tower_six_exponentials` to `t = Real.pi`:
unconditionally, at least one of `e^(i π^2)`, `^2 π`, `^3 π`, `^4 π`, `π^(π^2)`, `(^3 π)^π`,
`(^4 π)^π` is transcendental over `ℚ`. -/
theorem coupled_rank3_pi_tower_six_exponentials :
    Transcendental ℚ (Complex.exp (Complex.I * ((Real.pi ^ 2 : ℝ) : ℂ))) ∨
    Transcendental ℚ (tetration Real.pi 2) ∨
    Transcendental ℚ (tetration Real.pi 3) ∨
    Transcendental ℚ (tetration Real.pi 4) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ ((tetration Real.pi 3) ^ Real.pi) ∨
    Transcendental ℚ ((tetration Real.pi 4) ^ Real.pi) := by
  have hpi_irr : Irrational Real.pi := by
    rintro ⟨q, hq⟩
    exact PiTower.transcendental_pi (hq ▸ by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)
  have h := coupled_rank3_tower_six_exponentials PiTower.one_lt_pi hpi_irr
  have hsq : Real.pi * Real.pi = Real.pi ^ 2 := by ring
  have hpow : (tetration Real.pi 2) ^ Real.pi = Real.pi ^ (Real.pi ^ 2) := by
    rw [tetration_two, ← Real.rpow_mul Real.pi_pos.le, pow_two]
  simpa only [hsq, hpow] using h

/-! ## Section 4: Conditional 4-Variable Schanuel (`Schanuel4Prop`) Corollaries
(`restatement (conditional)`) -/

/-- Explicit 4-variable Schanuel property (`SC_4`) stated as an explicit `Prop` hypothesis:
for any 4 complex numbers `z : Fin 4 → ℂ` linearly independent over `ℚ`, the transcendence degree
over `ℚ` of `ℚ(z 0, …, z 3, exp (z 0), …, exp (z 3))` is at least `4`. -/
def Schanuel4Prop : Prop :=
  ∀ z : Fin 4 → ℂ,
    LinearIndependent ℚ z →
    (4 : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Full `SchanuelConjecture` implies `Schanuel4Prop`. -/
theorem schanuel_implies_schanuel4 (hS : PiTower.SchanuelConjecture) : Schanuel4Prop :=
  fun z hlin => hS 4 z hlin

/-- Adjoining a single element `a : ℂ` that is algebraic over `IntermediateField.adjoin ℚ s`
does not increase transcendence degree over `ℚ`. -/
theorem trdeg_adjoin_insert_algebraic_le (s : Set ℂ) {a : ℂ}
    (ha : IsAlgebraic (IntermediateField.adjoin ℚ s) a) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert a s)) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s) := by
  let K := IntermediateField.adjoin ℚ s
  let L := IntermediateField.adjoin ℚ (insert a s)
  have hKL : K ≤ L := IntermediateField.adjoin.mono ℚ _ _ (Set.subset_insert a s)
  let ι : K →ₐ[ℚ] L := IntermediateField.inclusion hKL
  let _ : Algebra K L := ι.toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr
    (IntermediateField.inclusion_injective hKL)
  have htr_add := trdeg_add_eq (A := L) ℚ K
  have halg_KL : Algebra.IsAlgebraic K L := by
    have ha_mem_L : a ∈ L :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert a s)
    have ha_alg_K : IsAlgebraic K (⟨a, ha_mem_L⟩ : L) := by
      rcases ha with ⟨p, hp, hpeval⟩
      refine ⟨p, hp, ?_⟩
      have hmap : L.val (Polynomial.aeval (⟨a, ha_mem_L⟩ : L) p) = Polynomial.aeval a p := by
        let φ : L →ₐ[K] ℂ :=
          { toRingHom := L.val.toRingHom
            commutes' := fun _ => rfl }
        exact (Polynomial.aeval_algHom_apply φ (⟨a, ha_mem_L⟩ : L) p).symm
      apply Subtype.ext
      change L.val (Polynomial.aeval (⟨a, ha_mem_L⟩ : L) p) = 0
      rw [hmap, hpeval]
    have hsub : L ≤
        ((IntermediateField.adjoin K {(⟨a, ha_mem_L⟩ : L)}).restrictScalars ℚ).map L.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rcases hy with hy_eq | hys
      · rw [hy_eq]
        exact ⟨⟨a, ha_mem_L⟩,
          IntermediateField.subset_adjoin K _ (Set.mem_singleton _), rfl⟩
      · refine ⟨ι ⟨y, IntermediateField.subset_adjoin ℚ s hys⟩, ?_, rfl⟩
        exact IntermediateField.algebraMap_mem _
          (⟨y, IntermediateField.subset_adjoin ℚ s hys⟩ : K)
    have htop : IntermediateField.adjoin K {(⟨a, ha_mem_L⟩ : L)} = ⊤ := by
      ext ⟨y, hy⟩
      simp only [IntermediateField.mem_top, iff_true]
      obtain ⟨z, hz, hzy⟩ := hsub hy
      have : z = ⟨y, hy⟩ := Subtype.ext hzy
      rwa [← this]
    have halg_adj :
        Algebra.IsAlgebraic K (IntermediateField.adjoin K {(⟨a, ha_mem_L⟩ : L)}) :=
      IntermediateField.isAlgebraic_adjoin_simple ha_alg_K.isIntegral
    constructor
    intro x
    have hx : x ∈ IntermediateField.adjoin K {(⟨a, ha_mem_L⟩ : L)} := by
      rw [htop]; trivial
    rcases halg_adj.isAlgebraic ⟨x, hx⟩ with ⟨p, hp, hpeval⟩
    refine ⟨p, hp, ?_⟩
    have hmap := Polynomial.aeval_algHom_apply
      (IntermediateField.val (IntermediateField.adjoin K {(⟨a, ha_mem_L⟩ : L)})) ⟨x, hx⟩ p
    simpa [hpeval] using hmap
  have htr_zero : Algebra.trdeg K L = 0 := trdeg_eq_zero
  rw [htr_zero, add_zero] at htr_add
  exact htr_add.symm.le

/-- Adjoining an element `a : ℂ` that is algebraic over `ℚ` does not increase transcendence
degree over `ℚ`. -/
theorem trdeg_adjoin_insert_isAlgebraic_rat_le (s : Set ℂ) {a : ℂ} (ha : IsAlgebraic ℚ a) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert a s)) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s) := by
  let K := IntermediateField.adjoin ℚ s
  have haK : IsAlgebraic K a := by
    rcases ha with ⟨p, hp, hpeval⟩
    refine ⟨p.map (algebraMap ℚ K), ?_, ?_⟩
    · exact Polynomial.map_ne_zero hp
    · rw [Polynomial.aeval_map_algebraMap]
      exact hpeval
  exact trdeg_adjoin_insert_algebraic_le s haK

/-- Lifting `IsAlgebraic ℚ x` from `ℝ` to `ℂ`. -/
private theorem isAlgebraic_ofReal {x : ℝ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ ((x : ℝ) : ℂ) := by
  rcases hx with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, ?_⟩
  have hcomp : Polynomial.aeval ((x : ℝ) : ℂ) p = ((Polynomial.aeval x p : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) x p)
  rw [hcomp, hpeval, Complex.ofReal_zero]

/-- Containment of the full 5-exponent coupled `π`-tower Schanuel set inside
`adjoin ℚ {I, log π, π, ^2 π, ^3 π, ^4 π}`. -/
private theorem coupled_pi_schanuel_subset {k : ℕ} (idx : Fin k → Fin 5) :
    IntermediateField.adjoin ℚ
        (Set.range (fun j => coupledTowerLogs Real.pi (idx j)) ∪
          Set.range (Complex.exp ∘ fun j => coupledTowerLogs Real.pi (idx j))) ≤
      IntermediateField.adjoin ℚ
        (insert Complex.I
          (Set.range
            ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ),
              ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ),
              ((tetration Real.pi 4 : ℝ) : ℂ)])) := by
  set S : Set ℂ :=
    insert Complex.I
      (Set.range
        ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ),
          ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ),
          ((tetration Real.pi 4 : ℝ) : ℂ)])
  let L := IntermediateField.adjoin ℚ S
  have hI : Complex.I ∈ L := IntermediateField.subset_adjoin ℚ S (Set.mem_insert _ _)
  have hlog : ((Real.log Real.pi : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have hpi : (Real.pi : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  have htet2 : ((tetration Real.pi 2 : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨2, rfl⟩)
  have htet3 : ((tetration Real.pi 3 : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨3, rfl⟩)
  have htet4 : ((tetration Real.pi 4 : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨4, rfl⟩)
  have hexp := coupled_pi_tower_exponentials
  rw [IntermediateField.adjoin_le_iff]
  rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · dsimp only
    generalize idx j = r
    fin_cases r
    · exact L.mul_mem hI hpi
    · exact hlog
    · change ((Real.pi * Real.log Real.pi : ℝ) : ℂ) ∈ L
      rw [Complex.ofReal_mul]; exact L.mul_mem hpi hlog
    · change (((Real.pi ^ Real.pi) * Real.log Real.pi : ℝ) : ℂ) ∈ L
      rw [← tetration_two, Complex.ofReal_mul]; exact L.mul_mem htet2 hlog
    · change (((Real.pi ^ (Real.pi ^ Real.pi)) * Real.log Real.pi : ℝ) : ℂ) ∈ L
      rw [← tetration_three, Complex.ofReal_mul]; exact L.mul_mem htet3 hlog
  · dsimp only [Function.comp_apply]
    generalize idx j = r
    fin_cases r
    · change Complex.exp (coupledTowerLogs Real.pi 0) ∈ L
      rw [hexp.1]; exact L.neg_mem L.one_mem
    · change Complex.exp (coupledTowerLogs Real.pi 1) ∈ L
      rw [hexp.2.1]; exact hpi
    · change Complex.exp (coupledTowerLogs Real.pi 2) ∈ L
      rw [hexp.2.2.1]; exact htet2
    · change Complex.exp (coupledTowerLogs Real.pi 3) ∈ L
      rw [hexp.2.2.2.1]; exact htet3
    · change Complex.exp (coupledTowerLogs Real.pi 4) ∈ L
      rw [hexp.2.2.2.2]; exact htet4

/-- **Conditional (`restatement (conditional)`) `Schanuel4Prop` Lower Bound on the `π`-Tower Field:**
Applying `Schanuel4Prop` to the unconditional rank-4 coupled exponent tuple
`exists_fin4_linIndep_coupled_pi_tower_logs` yields
`4 ≤ trdeg_ℚ ℚ(log π, π, ^2 π, ^3 π, ^4 π)`. -/
theorem schanuel4_implies_trdeg_pi_tower_ge_four (hS4 : Schanuel4Prop) :
    (4 : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range
            ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ),
              ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ),
              ((tetration Real.pi 4 : ℝ) : ℂ)])) := by
  obtain ⟨idx, _, hli⟩ := exists_fin4_linIndep_coupled_pi_tower_logs
  have h4 := hS4 (fun k => coupledTowerLogs Real.pi (idx k)) hli
  have hmono := trdeg_le_of_injective
    (IntermediateField.inclusion (coupled_pi_schanuel_subset idx))
    (IntermediateField.inclusion_injective _)
  exact h4.trans (hmono.trans (PiTower.trdeg_adjoin_insert_I_le _))

/-- **Conditional (`restatement (conditional)`) `Schanuel4Prop` Transcendence of `^2 π = π ^ π`:**
Explicit 4-variable Schanuel (`Schanuel4Prop`) ALONE implies `Transcendental ℚ (tetration Real.pi 2)`:
- If `^2 π = q ∈ ℚ` (`q > 0`), then `span_ℚ {1, π, ^2 π, ^3 π} = span_ℚ {1, π, ^3 π}` has
  `finrank ≥ 3` by `CauchyRiemannAndDim3.dim_span_superroot_ge_three`, making
  `z = ![I * π, log π, π * log π, (^3 π) * log π]` `ℚ`-linearly independent, while `^3 π = π^q`
  is algebraic over `ℚ(π)` (`(^3 π)^(q.den) = π^(q.num)`), trapping `z ∪ exp(z)` in an algebraic
  extension of the 3-generator field `ℚ(log π, π, ^4 π)` (`trdeg ≤ 3 < 4`).
- If `^2 π` is algebraic irrational, then `![1, π, ^2 π]` is `ℚ`-linearly independent, making
  `z = ![I * π, log π, π * log π, (^2 π) * log π]` `ℚ`-linearly independent, while `z ∪ exp(z)`
  lies in `ℚ(log π, π, ^3 π)(I, ^2 π)` (`trdeg ≤ 3 < 4`). -/
theorem schanuel4_implies_transcendental_tet2_pi (hS4 : Schanuel4Prop) :
    Transcendental ℚ (tetration Real.pi 2) := by
  intro halg2
  by_cases hrat : ∃ q : ℚ, tetration Real.pi 2 = (q : ℝ)
  · rcases hrat with ⟨q, hq⟩
    have hq_pos : (0 : ℚ) < q := by
      have : (0 : ℝ) < (q : ℝ) := hq ▸ tetration_pi_pos 2
      exact_mod_cast this
    have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    have hq_den_pos : 0 < q.den := q.pos
    -- From `^2 π = q ∈ ℚ`, `span {1, π, ^2 π, ^3 π} = span {1, π, ^3 π}`, so `![1, π, ^3 π]` is indep.
    let v3 : Fin 3 → ℝ := ![1, Real.pi, tetration Real.pi 3]
    have hspan_le :
        Submodule.span ℚ (Set.range (realTowerBase4 Real.pi)) ≤
          Submodule.span ℚ (Set.range v3) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · change Real.pi ^ Real.pi ∈ Submodule.span ℚ (Set.range v3)
        rw [← tetration_two, hq]
        have h1 : (1 : ℝ) ∈ Submodule.span ℚ (Set.range v3) :=
          Submodule.subset_span ⟨0, rfl⟩
        simpa [Rat.smul_def] using Submodule.smul_mem _ q h1
      · change Real.pi ^ (Real.pi ^ Real.pi) ∈ Submodule.span ℚ (Set.range v3)
        rw [← tetration_three]
        exact Submodule.subset_span ⟨2, rfl⟩
    have hfd3 : FiniteDimensional ℚ (Submodule.span ℚ (Set.range v3)) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    have hdim3 : 3 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range v3)) := by
      have h4 : 3 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (realTowerBase4 Real.pi))) := by
        rw [range_realTowerBase4_eq]
        exact PiTower.CauchyRiemannAndDim3.dim_span_superroot_ge_three PiTower.one_lt_pi pi_not_int
      exact h4.trans (Submodule.finrank_mono hspan_le)
    have hv3_li : LinearIndependent ℚ v3 := by
      have hcard_le : Module.finrank ℚ (Submodule.span ℚ (Set.range v3)) ≤ 3 :=
        finrank_span_range_le v3
      have heq : Fintype.card (Fin 3) = Module.finrank ℚ (Submodule.span ℚ (Set.range v3)) := by
        rw [Fintype.card_fin]; omega
      exact linearIndependent_iff_card_eq_finrank_span.mpr heq
    have hscaled := linearIndependent_mul_right_real hv3_li PiTower.log_pi_ne_zero
    let z : Fin 4 → ℂ :=
      Fin.cons (Complex.I * (Real.pi : ℂ)) (fun k : Fin 3 => ((v3 k * Real.log Real.pi : ℝ) : ℂ))
    have hz_li : LinearIndependent ℚ z :=
      linearIndependent_cons_I_mul_of_real hscaled Real.pi_ne_zero
    have h4 := hS4 z hz_li
    -- Upper bound: `z ∪ exp(z)` lies in `ℚ(log π, π, ^4 π)(I, ^3 π)`, algebraic over `ℚ(log π, π, ^4 π)`.
    let gen3 : Fin 3 → ℂ :=
      ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ), ((tetration Real.pi 4 : ℝ) : ℂ)]
    let F := IntermediateField.adjoin ℚ (Set.range gen3)
    have hpi_F : (Real.pi : ℂ) ∈ F :=
      IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have htet3_alg_F : IsAlgebraic F ((tetration Real.pi 3 : ℝ) : ℂ) := by
      let numNat : ℕ := q.num.toNat
      have hnum_eq : (numNat : ℤ) = q.num := Int.toNat_of_nonneg hq_num_pos.le
      have hpow_R : (tetration Real.pi 3) ^ q.den = Real.pi ^ numNat := by
        rw [tetration_three, ← tetration_two, hq, ← Real.rpow_natCast,
          ← Real.rpow_mul Real.pi_pos.le]
        have hexp : (q : ℝ) * (q.den : ℝ) = (numNat : ℝ) := by
          have hQ : q * (q.den : ℚ) = (numNat : ℚ) := by
            rw [Rat.mul_den_eq_num, ← hnum_eq, Int.cast_natCast]
          exact_mod_cast hQ
        rw [hexp, Real.rpow_natCast]
      let cF : F := ⟨(Real.pi : ℂ) ^ numNat, F.pow_mem hpi_F numNat⟩
      refine ⟨Polynomial.X ^ q.den - Polynomial.C cF, ?_, ?_⟩
      · intro hzero
        have hcoeff := congrArg (fun p : Polynomial F => p.coeff q.den) hzero
        have hne : q.den ≠ 0 := hq_den_pos.ne'
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, hne] at hcoeff
      · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        change ((tetration Real.pi 3 : ℝ) : ℂ) ^ q.den - (Real.pi : ℂ) ^ numNat = 0
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hpow_R, sub_self]
    let L := IntermediateField.adjoin ℚ
      (insert Complex.I (insert ((tetration Real.pi 3 : ℝ) : ℂ) (Set.range gen3)))
    have hsub :
        IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) ≤ L := by
      have hI : Complex.I ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
      have htet3 : ((tetration Real.pi 3 : ℝ) : ℂ) ∈ L :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hlog : ((Real.log Real.pi : ℝ) : ℂ) ∈ L :=
        IntermediateField.subset_adjoin ℚ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
      have hpi : (Real.pi : ℂ) ∈ L :=
        IntermediateField.subset_adjoin ℚ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩))
      have htet4 : ((tetration Real.pi 4 : ℝ) : ℂ) ∈ L :=
        IntermediateField.subset_adjoin ℚ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨2, rfl⟩))
      rw [IntermediateField.adjoin_le_iff]
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact L.mul_mem hI hpi
        · change (((1 : ℝ) * Real.log Real.pi : ℝ) : ℂ) ∈ L
          simpa using hlog
        · change ((Real.pi * Real.log Real.pi : ℝ) : ℂ) ∈ L
          rw [Complex.ofReal_mul]; exact L.mul_mem hpi hlog
        · change ((tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) ∈ L
          rw [Complex.ofReal_mul]; exact L.mul_mem htet3 hlog
      · simp only [Function.comp_apply]
        fin_cases i
        · change Complex.exp (Complex.I * (Real.pi : ℂ)) ∈ L
          rw [mul_comm, Complex.exp_pi_mul_I]; exact L.neg_mem L.one_mem
        · change Complex.exp (((1 : ℝ) * Real.log Real.pi : ℝ) : ℂ) ∈ L
          rw [exp_real_mul_log_eq_rpow Real.pi_pos, Real.rpow_one]; exact hpi
        · change Complex.exp ((Real.pi * Real.log Real.pi : ℝ) : ℂ) ∈ L
          rw [exp_real_mul_log_eq_rpow Real.pi_pos, ← tetration_two, hq]
          simp
        · change Complex.exp ((tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) ∈ L
          rw [exp_real_mul_log_eq_rpow Real.pi_pos]
          exact htet4
    have htr_le3 : Algebra.trdeg ℚ L ≤ (3 : Cardinal) := by
      have h1 := PiTower.trdeg_adjoin_insert_I_le
        (insert ((tetration Real.pi 3 : ℝ) : ℂ) (Set.range gen3))
      have h2 := trdeg_adjoin_insert_algebraic_le (Set.range gen3) htet3_alg_F
      have h3 := PiTower.trdeg_adjoin_range_le gen3
      exact h1.trans (h2.trans (by simpa using h3))
    have hmono :
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) ≤
          Algebra.trdeg ℚ L :=
      trdeg_le_of_injective (IntermediateField.inclusion hsub)
        (IntermediateField.inclusion_injective _)
    have h4le3 : (4 : Cardinal) ≤ (3 : Cardinal) := h4.trans (hmono.trans htr_le3)
    have h4le3_nat : (4 : ℕ) ≤ 3 := by exact_mod_cast h4le3
    omega
  · -- Subcase 2: `^2 π` is algebraic and irrational.
    have hirr2 : Irrational (tetration Real.pi 2) := by
      rintro ⟨q, hq⟩
      exact hrat ⟨q, hq.symm⟩
    set v3 : Fin 3 → ℝ := ![(1 : ℝ), Real.pi, tetration Real.pi 2]
    have hv3_li : LinearIndependent ℚ v3 :=
      PiTower.DisjunctiveAndNesterenkoTowers.linIndep_one_pi_tet2_of_alg_irrational halg2 hirr2
    have hscaled := linearIndependent_mul_right_real hv3_li PiTower.log_pi_ne_zero
    set z : Fin 4 → ℂ :=
      Fin.cons (Complex.I * (Real.pi : ℂ))
        (fun k : Fin 3 => ((v3 k * Real.log Real.pi : ℝ) : ℂ))
    have hz_li : LinearIndependent ℚ z :=
      linearIndependent_cons_I_mul_of_real hscaled Real.pi_ne_zero
    have h4 := hS4 z hz_li
    set gen3 : Fin 3 → ℂ :=
      ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ)]
    set L := IntermediateField.adjoin ℚ
      (insert Complex.I (insert ((tetration Real.pi 2 : ℝ) : ℂ) (Set.range gen3)))
    have hsub :
        IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) ≤ L := by
      have hI : Complex.I ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
      have htet2 : ((tetration Real.pi 2 : ℝ) : ℂ) ∈ L :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hlog : ((Real.log Real.pi : ℝ) : ℂ) ∈ L :=
        IntermediateField.subset_adjoin ℚ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
      have hpi : (Real.pi : ℂ) ∈ L :=
        IntermediateField.subset_adjoin ℚ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩))
      have htet3 : ((tetration Real.pi 3 : ℝ) : ℂ) ∈ L :=
        IntermediateField.subset_adjoin ℚ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨2, rfl⟩))
      rw [IntermediateField.adjoin_le_iff]
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact L.mul_mem hI hpi
        · change (((1 : ℝ) * Real.log Real.pi : ℝ) : ℂ) ∈ L
          simpa using hlog
        · change ((Real.pi * Real.log Real.pi : ℝ) : ℂ) ∈ L
          rw [Complex.ofReal_mul]; exact L.mul_mem hpi hlog
        · change ((tetration Real.pi 2 * Real.log Real.pi : ℝ) : ℂ) ∈ L
          rw [Complex.ofReal_mul]; exact L.mul_mem htet2 hlog
      · simp only [Function.comp_apply]
        fin_cases i
        · change Complex.exp (Complex.I * (Real.pi : ℂ)) ∈ L
          rw [mul_comm, Complex.exp_pi_mul_I]; exact L.neg_mem L.one_mem
        · change Complex.exp (((1 : ℝ) * Real.log Real.pi : ℝ) : ℂ) ∈ L
          rw [exp_real_mul_log_eq_rpow Real.pi_pos, Real.rpow_one]; exact hpi
        · change Complex.exp ((Real.pi * Real.log Real.pi : ℝ) : ℂ) ∈ L
          rw [exp_real_mul_log_eq_rpow Real.pi_pos, ← tetration_two]; exact htet2
        · change Complex.exp ((tetration Real.pi 2 * Real.log Real.pi : ℝ) : ℂ) ∈ L
          rw [exp_real_mul_log_eq_rpow Real.pi_pos]; exact htet3
    have htr_le3 : Algebra.trdeg ℚ L ≤ (3 : Cardinal) := by
      have h1 := PiTower.trdeg_adjoin_insert_I_le
        (insert ((tetration Real.pi 2 : ℝ) : ℂ) (Set.range gen3))
      have h2 := trdeg_adjoin_insert_isAlgebraic_rat_le (Set.range gen3) (isAlgebraic_ofReal halg2)
      have h3 := PiTower.trdeg_adjoin_range_le gen3
      exact h1.trans (h2.trans (by simpa using h3))
    have hmono :
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) ≤
          Algebra.trdeg ℚ L :=
      trdeg_le_of_injective (IntermediateField.inclusion hsub)
        (IntermediateField.inclusion_injective _)
    have h4le3 : (4 : Cardinal) ≤ (3 : Cardinal) := h4.trans (hmono.trans htr_le3)
    have h4le3_nat : (4 : ℕ) ≤ 3 := by exact_mod_cast h4le3
    omega

/-- **Conditional (`restatement (conditional)`) `Schanuel4Prop` Exclusion of Simultaneous
Algebraic `^2 π` and Integral `^4 π`:**
Under `Schanuel4Prop`, `^2 π` cannot be algebraic while `^4 π` is an integer. -/
theorem schanuel4_coupled_implies_not_alg_tet2_and_tet4_int (hS4 : Schanuel4Prop) :
    ¬ (IsAlgebraic ℚ (tetration Real.pi 2) ∧ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)) :=
  fun ⟨halg2, _⟩ => schanuel4_implies_transcendental_tet2_pi hS4 halg2

/-- **Conditional (`restatement (conditional)`) `Schanuel4Prop` Forced Algebraic Independence under
Algebraic `^4 π`:**
Under `Schanuel4Prop`, if `tetration Real.pi 4` is algebraic over `ℚ` (in particular, an integer),
then the four numbers `![log π, π, ^2 π, ^3 π]` MUST be algebraically independent over `ℚ`. -/
theorem schanuel4_and_alg_tet4_implies_algIndep_log_pi_tet3 (hS4 : Schanuel4Prop)
    (halg4 : IsAlgebraic ℚ (tetration Real.pi 4)) :
    AlgebraicIndependent ℚ
      ![Real.log Real.pi, Real.pi, tetration Real.pi 2, tetration Real.pi 3] := by
  let v4 : Fin 4 → ℂ :=
    ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ),
      ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ)]
  have h5_eq :
      Set.range
        ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ),
          ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ),
          ((tetration Real.pi 4 : ℝ) : ℂ)] =
        insert ((tetration Real.pi 4 : ℝ) : ℂ) (Set.range v4) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
      · exact Or.inr ⟨3, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨4, rfl⟩
      · fin_cases j
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
  have hge4 := schanuel4_implies_trdeg_pi_tower_ge_four hS4
  rw [h5_eq] at hge4
  have hle_v4 :
      (4 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range v4)) :=
    hge4.trans (trdeg_adjoin_insert_isAlgebraic_rat_le (Set.range v4) (isAlgebraic_ofReal halg4))
  have hind_C : AlgebraicIndependent ℚ v4 :=
    PiTower.algIndep_of_card_le_trdeg_adjoin v4 (by simpa using hle_v4)
  have hv4_eq :
      v4 = fun i : Fin 4 =>
        ((![Real.log Real.pi, Real.pi, tetration Real.pi 2, tetration Real.pi 3] i : ℝ) : ℂ) := by
    ext i; fin_cases i <;> rfl
  rw [hv4_eq] at hind_C
  exact PiTower.algIndep_real_of_ofReal hind_C

/-- **Conditional (`restatement (conditional)`) `Schanuel4Prop` + Algebraic `^4 π` Forces Full
Rank-5 Linear Independence of `coupledTowerLogs Real.pi`:**
Under `Schanuel4Prop` and `IsAlgebraic ℚ (tetration Real.pi 4)`, all five complex exponents
`coupledTowerLogs Real.pi = ![I * π, log π, π * log π, (^2 π) * log π, (^3 π) * log π]` are
`ℚ`-linearly independent in `ℂ`. -/
theorem schanuel4_and_alg_tet4_implies_linIndep_coupled_pi_tower_logs (hS4 : Schanuel4Prop)
    (halg4 : IsAlgebraic ℚ (tetration Real.pi 4)) :
    LinearIndependent ℚ (coupledTowerLogs Real.pi) := by
  have hind4 := schanuel4_and_alg_tet4_implies_algIndep_log_pi_tet3 hS4 halg4
  have hind3 : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3] := by
    have hcomp := hind4.comp (Fin.succ : Fin 3 → Fin 4) (Fin.succ_injective 3)
    have heq :
        (![Real.log Real.pi, Real.pi, tetration Real.pi 2, tetration Real.pi 3] ∘
          (Fin.succ : Fin 3 → Fin 4)) =
          ![Real.pi, tetration Real.pi 2, tetration Real.pi 3] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcomp
  have hlin4 := PiTower.algIndep_tet3_implies_linIndep_one_pi_tet2_tet3 hind3
  have hscaled := linearIndependent_mul_right_real hlin4 PiTower.log_pi_ne_zero
  have hcons := linearIndependent_cons_I_mul_of_real hscaled Real.pi_ne_zero
  have heq :
      Fin.cons (Complex.I * (Real.pi : ℂ))
          (fun k : Fin 4 =>
            ((![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3] k * Real.log Real.pi : ℝ) :
              ℂ)) =
        coupledTowerLogs Real.pi := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [Fin.cons_succ]
      fin_cases j <;> simp [coupledTowerLogs]
  rwa [heq] at hcons

/-- **Conditional (`restatement (conditional)`) `Schanuel4Prop` + Any Algebraic Dependence Among
`{log π, π, ^2 π, ^3 π}` Implies `Transcendental ℚ (^4 π)` and `^4 π ∉ ℤ`.** -/
theorem schanuel4_and_alg_dep_implies_transcendental_tet4_pi (hS4 : Schanuel4Prop)
    (hdep : ¬ AlgebraicIndependent ℚ
      ![Real.log Real.pi, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) :
    Transcendental ℚ (tetration Real.pi 4) :=
  fun halg4 => hdep (schanuel4_and_alg_tet4_implies_algIndep_log_pi_tet3 hS4 halg4)

theorem schanuel4_and_alg_dep_implies_tet4_pi_not_int (hS4 : Schanuel4Prop)
    (hdep : ¬ AlgebraicIndependent ℚ
      ![Real.log Real.pi, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) :
    ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  apply schanuel4_and_alg_dep_implies_transcendental_tet4_pi hS4 hdep
  rw [hN]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-- **Conditional (`restatement (conditional)`) `Schanuel4Prop` + Single 5-Tuple Point
`SchanuelAt (coupledTowerLogs Real.pi)` Implies `Transcendental ℚ (^4 π)` and `^4 π ∉ ℤ`:**
Our unconditional coupled rank-4 lattice + `Schanuel4Prop` automatically discharges the
`LinearIndependent ℚ (coupledTowerLogs Real.pi)` prerequisite under `IsAlgebraic ℚ (^4 π)`,
eliminating all linear-independence assumptions from the 5-tuple Schanuel reduction. -/
theorem schanuel4_and_schanuelAt5_implies_transcendental_tet4_pi (hS4 : Schanuel4Prop)
    (hS5 : PiTower.SchanuelAt (coupledTowerLogs Real.pi)) :
    Transcendental ℚ (tetration Real.pi 4) := by
  intro halg4
  have hlin5 := schanuel4_and_alg_tet4_implies_linIndep_coupled_pi_tower_logs hS4 halg4
  have hge5 := hS5 hlin5
  have hsub := coupled_pi_schanuel_subset (id : Fin 5 → Fin 5)
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective _)
  let v4 : Fin 4 → ℂ :=
    ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ),
      ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ)]
  have h5_eq :
      Set.range
        ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ),
          ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ),
          ((tetration Real.pi 4 : ℝ) : ℂ)] =
        insert ((tetration Real.pi 4 : ℝ) : ℂ) (Set.range v4) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
      · exact Or.inr ⟨3, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨4, rfl⟩
      · fin_cases j
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
  have htr_le4 :
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (insert Complex.I
            (Set.range
              ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ),
                ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ),
                ((tetration Real.pi 4 : ℝ) : ℂ)]))) ≤ (4 : Cardinal) := by
    refine (PiTower.trdeg_adjoin_insert_I_le _).trans ?_
    rw [h5_eq]
    refine (trdeg_adjoin_insert_isAlgebraic_rat_le (Set.range v4) (isAlgebraic_ofReal halg4)).trans ?_
    simpa using PiTower.trdeg_adjoin_range_le v4
  have h5le4 : (5 : Cardinal) ≤ (4 : Cardinal) := by
    have hge5' : (5 : Cardinal) ≤
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range (fun j => coupledTowerLogs Real.pi (id j)) ∪
              Set.range (Complex.exp ∘ fun j => coupledTowerLogs Real.pi (id j)))) := by
      simpa using hge5
    exact hge5'.trans (hmono.trans htr_le4)
  have h5le4_nat : (5 : ℕ) ≤ 4 := by exact_mod_cast h5le4
  omega

theorem schanuel4_and_schanuelAt5_implies_tet4_pi_not_int (hS4 : Schanuel4Prop)
    (hS5 : PiTower.SchanuelAt (coupledTowerLogs Real.pi)) :
    ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  apply schanuel4_and_schanuelAt5_implies_transcendental_tet4_pi hS4 hS5
  rw [hN]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-! ## Section 5: O3 Hypothesis-Necessity & Non-Vacuity Witnesses -/

/-- **O3 Witness 1 (`ω ≠ 0` required in `linearIndependent_cons_mul_I_of_real`):**
For `v = ![(1 : ℝ)]` (which is `ℚ`-linearly independent) and `ω = 0`,
`Fin.cons ((0 : ℝ) * Complex.I) (fun k => ((v k : ℝ) : ℂ))` fails `LinearIndependent ℚ`. -/
theorem o3_omega_nonzero_needed :
    ∃ v : Fin 1 → ℝ,
      LinearIndependent ℚ v ∧
        ¬ LinearIndependent ℚ
          (Fin.cons (((0 : ℝ) : ℂ) * Complex.I) (fun k : Fin 1 => ((v k : ℝ) : ℂ))) := by
  refine ⟨![(1 : ℝ)], ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 = 0 := by simpa [Rat.smul_def] using hg
    intro i
    fin_cases i
    exact h0
  · intro hli
    have h0 := (Fintype.linearIndependent_iff.mp hli) ![1, 0] (by
      simp [Fin.sum_univ_two, Rat.smul_def]) 0
    norm_num at h0

/-- **O3 Witness 2 (Non-integrality of `t` required for rank `≥ 4`):**
At the integer base `t = 2 > 1`, `coupledTowerLogs 2` lies inside the 2-dimensional `ℚ`-span of
`![Complex.I * Real.pi, (Real.log 2 : ℂ)]`, so its `ℚ`-span has `finrank ≤ 2 < 4`. -/
theorem o3_nonint_needed_for_rank4 :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (coupledTowerLogs 2))) < 4 := by
  let b2 : Fin 2 → ℂ := ![Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)]
  have hsub : Submodule.span ℚ (Set.range (coupledTowerLogs 2)) ≤
      Submodule.span ℚ (Set.range b2) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hb0 : Complex.I * (Real.pi : ℂ) ∈ Submodule.span ℚ (Set.range b2) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hb1 : ((Real.log 2 : ℝ) : ℂ) ∈ Submodule.span ℚ (Set.range b2) :=
      Submodule.subset_span ⟨1, rfl⟩
    fin_cases i
    · exact hb0
    · exact hb1
    · change ((2 * Real.log 2 : ℝ) : ℂ) ∈ Submodule.span ℚ (Set.range b2)
      have hsmul : (2 : ℚ) • ((Real.log 2 : ℝ) : ℂ) = ((2 * Real.log 2 : ℝ) : ℂ) := by
        simp [Rat.smul_def]
      rw [← hsmul]
      exact Submodule.smul_mem _ (2 : ℚ) hb1
    · change ((((2 : ℝ) ^ (2 : ℝ)) * Real.log 2 : ℝ) : ℂ) ∈ Submodule.span ℚ (Set.range b2)
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have hsmul : (4 : ℚ) • ((Real.log 2 : ℝ) : ℂ) = ((((2 : ℝ) ^ (2 : ℝ)) * Real.log 2 : ℝ) : ℂ) := by
        rw [h22]; simp [Rat.smul_def]
      rw [← hsmul]
      exact Submodule.smul_mem _ (4 : ℚ) hb1
    · change ((((2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℝ))) * Real.log 2 : ℝ) : ℂ) ∈
        Submodule.span ℚ (Set.range b2)
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have hsmul :
          (16 : ℚ) • ((Real.log 2 : ℝ) : ℂ) =
            ((((2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℝ))) * Real.log 2 : ℝ) : ℂ) := by
        rw [h22, h24]; simp [Rat.smul_def]
      rw [← hsmul]
      exact Submodule.smul_mem _ (16 : ℚ) hb1
  have hfd2 : FiniteDimensional ℚ (Submodule.span ℚ (Set.range b2)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have hle2 : Module.finrank ℚ (Submodule.span ℚ (Set.range b2)) ≤ 2 :=
    finrank_span_range_le b2
  exact lt_of_le_of_lt ((Submodule.finrank_mono hsub).trans hle2) (by decide)

/-- Helper computing exact values of `tetration 2 k` for `k = 2, 3, 4`. -/
private theorem tetration_two_vals :
    tetration (2 : ℝ) 2 = 4 ∧
    tetration (2 : ℝ) 3 = 16 ∧
    tetration (2 : ℝ) 4 = 65536 := by
  have h2 : tetration (2 : ℝ) 2 = 4 := by
    rw [tetration_two, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h3 : tetration (2 : ℝ) 3 = 16 := by
    rw [tetration_succ, h2, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h4 : tetration (2 : ℝ) 4 = 65536 := by
    rw [tetration_succ, h3, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  exact ⟨h2, h3, h4⟩

/-- **O3 Witness 3 (`Irrational t` required in `coupled_rank3_tower_six_exponentials`):**
At the integer base `t = 2 > 1`, all 7 values in `coupled_rank3_tower_six_exponentials` are
algebraic over `ℚ` (in fact integers `1, 4, 16, 65536, 16, 256, 65536^2`). -/
theorem o3_irrational_needed_for_coupled_six_exp :
    ¬ (Transcendental ℚ (Complex.exp (Complex.I * ((Real.pi * 2 : ℝ) : ℂ))) ∨
       Transcendental ℚ (tetration (2 : ℝ) 2) ∨
       Transcendental ℚ (tetration (2 : ℝ) 3) ∨
       Transcendental ℚ (tetration (2 : ℝ) 4) ∨
       Transcendental ℚ ((tetration (2 : ℝ) 2) ^ (2 : ℝ)) ∨
       Transcendental ℚ ((tetration (2 : ℝ) 3) ^ (2 : ℝ)) ∨
       Transcendental ℚ ((tetration (2 : ℝ) 4) ^ (2 : ℝ))) := by
  obtain ⟨h2, h3, h4⟩ := tetration_two_vals
  have hrat_alg_R : ∀ q : ℚ, IsAlgebraic ℚ (q : ℝ) := fun q => by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)
  have he : Complex.exp (Complex.I * ((Real.pi * 2 : ℝ) : ℂ)) = 1 := by
    have harg : Complex.I * ((Real.pi * 2 : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  rintro (ht | ht | ht | ht | ht | ht | ht)
  · rw [he] at ht
    exact ht (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (1 : ℚ)))
  · rw [h2] at ht
    exact ht (by simpa using hrat_alg_R 4)
  · rw [h3] at ht
    exact ht (by simpa using hrat_alg_R 16)
  · rw [h4] at ht
    exact ht (by simpa using hrat_alg_R 65536)
  · rw [h2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ht
    exact ht (((hrat_alg_R 4).isIntegral.pow 2).isAlgebraic)
  · rw [h3, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ht
    exact ht (((hrat_alg_R 16).isIntegral.pow 2).isAlgebraic)
  · rw [h4, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ht
    exact ht (((hrat_alg_R 65536).isIntegral.pow 2).isAlgebraic)

/-- **O3 Witness 4 (`LinearIndependent ℚ z` required in `Schanuel4Prop`):**
For the `ℚ`-dependent 4-tuple `z = ![0, 1, 2, 3]`, the field `ℚ(z, exp(z))` is contained in
`ℚ(Complex.exp 1)`, which has `Algebra.trdeg ℚ ≤ 1 < 4`. -/
theorem o3_schanuel4_linIndep_needed :
    ∃ z : Fin 4 → ℂ,
      Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) <
        (4 : Cardinal) := by
  let z : Fin 4 → ℂ := ![(0 : ℂ), 1, 2, 3]
  refine ⟨z, ?_⟩
  let gen1 : Fin 1 → ℂ := ![Complex.exp 1]
  let L := IntermediateField.adjoin ℚ (Set.range gen1)
  have he1 : Complex.exp 1 ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hsub : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact L.zero_mem
      · exact L.one_mem
      · change (2 : ℂ) ∈ L
        have h2 : (2 : ℂ) = 1 + 1 := by norm_num
        rw [h2]; exact L.add_mem L.one_mem L.one_mem
      · change (3 : ℂ) ∈ L
        have h3 : (3 : ℂ) = 1 + 1 + 1 := by norm_num
        rw [h3]; exact L.add_mem (L.add_mem L.one_mem L.one_mem) L.one_mem
    · simp only [Function.comp_apply]
      fin_cases i
      · change Complex.exp 0 ∈ L
        rw [Complex.exp_zero]; exact L.one_mem
      · exact he1
      · change Complex.exp 2 ∈ L
        have h2 : Complex.exp (2 : ℂ) = Complex.exp 1 ^ 2 := by
          rw [← Complex.exp_nat_mul]; norm_num
        rw [h2]; exact L.pow_mem he1 2
      · change Complex.exp 3 ∈ L
        have h3 : Complex.exp (3 : ℂ) = Complex.exp 1 ^ 3 := by
          rw [← Complex.exp_nat_mul]; norm_num
        rw [h3]; exact L.pow_mem he1 3
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective _)
  have hle1 : Algebra.trdeg ℚ L ≤ (1 : Cardinal) := by
    simpa using PiTower.trdeg_adjoin_range_le gen1
  have h1lt4 : (1 : Cardinal) < (4 : Cardinal) := by exact_mod_cast (show (1 : ℕ) < 4 by decide)
  exact lt_of_le_of_lt (hmono.trans hle1) h1lt4

/-- **O3 Witness 5 (Non-vacuity of `schanuel4_coupled_implies_not_alg_tet2_and_tet4_int`):**
At base `t = 2`, the conjunction `IsAlgebraic ℚ (tetration t 2) ∧ ∃ N : ℤ, tetration t 4 = N`
is satisfiable (`^2 2 = 4`, `^4 2 = 65536`), confirming that the conditional exclusion at `t = π`
is non-tautological in the base `t`. -/
theorem o3_tet2_alg_and_tet4_int_at_two :
    IsAlgebraic ℚ (tetration (2 : ℝ) 2) ∧ ∃ N : ℤ, tetration (2 : ℝ) 4 = (N : ℝ) := by
  obtain ⟨h2, _, h4⟩ := tetration_two_vals
  refine ⟨?_, 65536, ?_⟩
  · rw [h2]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (4 : ℚ))
  · simpa using h4

end PiTower.CoupledComplexTowerRank4
