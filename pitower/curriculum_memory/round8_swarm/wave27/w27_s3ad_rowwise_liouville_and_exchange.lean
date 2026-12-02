import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import PiTower.Verified.SchneiderEngine

/-
# Strike 3 (Siegel-Shidlovskii 1959), Nodes S3a and S3d

This staging module provides two foundational ingredients for the Siegel-Shidlovskii
determinant and rank-completion pipeline:
1. `one_le_norm_det_mul_house_rowwise` (Node S3a): row-wise Liouville lower bound for a
   nonzero determinant over a number field `K`, allowing row-dependent denominator
   exponents `e x` and row-dependent entry house bounds `H x`.
2. `exists_completion` (Node S3d): Steinitz-style exchange step extending a linearly
   independent family `b : Fin s → Fin m → K` by `m - s` distinct rows of an
   invertible `m × m` matrix `Matrix.of rows` to a linearly independent family.
3. O3 controls `o3_rowwise_liouville_needs_det_ne_zero` and
   `o3_exists_completion_needs_det_ne_zero` verifying necessity of the nonzero
   determinant hypotheses.
-/

namespace PiTower.Staging.W27S3ADRowwiseLiouvilleAndExchange

open scoped NumberField

private theorem norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (r : n → ℝ) (hr : ∀ i j, ‖M i j‖ ≤ r i) :
    ‖M.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, r i := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm n, ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ ∏ i, r i := by
    intro σ
    have h1 : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ = ‖∏ i, M (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, norm_prod]
    calc ∏ i, ‖M (σ i) i‖
        ≤ ∏ i, r (σ i) := by
          gcongr with i _
          exact hr (σ i) i
      _ = ∏ i, r i := Equiv.prod_comp σ r
  calc ‖∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i‖
      ≤ ∑ σ : Equiv.Perm n, ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, ∏ i, r i := Finset.sum_le_sum fun σ _ => hterm σ
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, r i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem house_le_of_forall_embedding {K : Type*} [Field K] [NumberField K]
    {x : K} {C : ℝ} (h : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ C) :
    NumberField.house x ≤ C := by
  rw [NumberField.house_eq_sup']
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := K →+* ℂ))
    (fun φ : K →+* ℂ => ‖φ x‖₊)
  rw [hφ]
  exact h φ

/-- Row-wise Liouville inequality for a nonzero determinant over a number field `K`.
Scaling row `x` by `q ^ e x` yields an integral matrix `N'` whose nonzero determinant
has rational norm at least `1`, and bounding the conjugate embeddings of `N'.det`
row-by-row produces the stated lower bound on `‖σ N.det‖`. -/
theorem one_le_norm_det_mul_house_rowwise {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n K) {q : ℕ} (hq : 1 ≤ q)
    (e : n → ℕ) (H : n → ℝ)
    (hint : ∀ x y, IsIntegral ℤ ((q : K) ^ e x * N x y))
    (hH : ∀ x y, NumberField.house (N x y) ≤ H x) (hdet : N.det ≠ 0) :
    1 ≤ (q : ℝ) ^ (∑ x, e x) * ‖σ N.det‖ *
      (((Fintype.card n).factorial : ℝ) * ∏ x, ((q : ℝ) ^ e x * H x)) ^
        (Module.finrank ℚ K - 1) := by
  have hq_ne : q ≠ 0 := Nat.one_le_iff_ne_zero.mp hq
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne
  let N' : Matrix n n K := Matrix.diagonal (fun x => (q : K) ^ e x) * N
  have hint' : ∀ x y, IsIntegral ℤ (N' x y) := fun x y => by
    simpa [N', Matrix.diagonal_mul] using hint x y
  have hdet' : N'.det = (q : K) ^ (∑ x, e x) * N.det := by
    simp only [N', Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  have hne : N'.det ≠ 0 := by
    rw [hdet']
    exact mul_ne_zero (pow_ne_zero _ hq0) hdet
  let η : 𝓞 K := ⟨N'.det, IsIntegral.det hint'⟩
  have h1 : (1 : ℝ) ≤ ‖Algebra.norm ℚ (η : K)‖ :=
    PiTower.SchneiderEngine.one_le_norm_algebraNorm_of_ne_zero η hne
  have h2 := NumberField.norm_norm_le_norm_mul_house_pow (η : K) σ
  have hηval : (η : K) = N'.det := rfl
  rw [hηval] at h1 h2
  have hhouse : NumberField.house N'.det ≤
      ((Fintype.card n).factorial : ℝ) * ∏ x, ((q : ℝ) ^ e x * H x) := by
    apply house_le_of_forall_embedding
    intro φ
    rw [RingHom.map_det]
    refine norm_det_le_factorial_mul_prod (φ.mapMatrix N') (fun x => (q : ℝ) ^ e x * H x) ?_
    intro x y
    have hxy : (φ.mapMatrix N') x y = (q : ℂ) ^ e x * φ (N x y) := by
      change φ (N' x y) = (q : ℂ) ^ e x * φ (N x y)
      rw [show N' x y = (q : K) ^ e x * N x y by simp [N', Matrix.diagonal_mul],
        map_mul, map_pow, map_natCast]
    rw [hxy, norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      ((NumberField.norm_embedding_le_house (N x y) φ).trans (hH x y)) (by positivity)
  have hσ : ‖σ N'.det‖ = (q : ℝ) ^ (∑ x, e x) * ‖σ N.det‖ := by
    rw [hdet', map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
  have h4 : NumberField.house N'.det ^ (Module.finrank ℚ K - 1) ≤
      (((Fintype.card n).factorial : ℝ) * ∏ x, ((q : ℝ) ^ e x * H x)) ^
        (Module.finrank ℚ K - 1) :=
    pow_le_pow_left₀ (NumberField.house_nonneg _) hhouse _
  calc (1 : ℝ) ≤ ‖Algebra.norm ℚ N'.det‖ := h1
    _ ≤ ‖σ N'.det‖ * NumberField.house N'.det ^ (Module.finrank ℚ K - 1) := h2
    _ ≤ ‖σ N'.det‖ *
          (((Fintype.card n).factorial : ℝ) * ∏ x, ((q : ℝ) ^ e x * H x)) ^
            (Module.finrank ℚ K - 1) :=
        mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = (q : ℝ) ^ (∑ x, e x) * ‖σ N.det‖ *
          (((Fintype.card n).factorial : ℝ) * ∏ x, ((q : ℝ) ^ e x * H x)) ^
            (Module.finrank ℚ K - 1) := by
        rw [hσ]

/-- Linear-algebra exchange step (Node S3d): any linearly independent family
`b : Fin s → Fin m → K` can be completed by `m - s` distinct rows from a nonsingular
`m × m` matrix `Matrix.of rows` while preserving linear independence. -/
theorem exists_completion {K : Type*} [Field K] {m s : ℕ} (b : Fin s → Fin m → K)
    (hb : LinearIndependent K b) (rows : Fin m → Fin m → K)
    (hrows : Matrix.det (Matrix.of rows) ≠ 0) :
    ∃ sel : Fin (m - s) → Fin m, Function.Injective sel ∧
      LinearIndependent K (Sum.elim (fun i => rows (sel i)) b) := by
  classical
  have hunit : IsUnit (Matrix.of rows) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hrows)
  have hrow_eq : (Matrix.of rows).row = rows := by
    ext i j
    simp
  have hrows_li : LinearIndependent K rows :=
    hrow_eq ▸ Matrix.linearIndependent_row_iff_isUnit.mpr hunit
  have hrows_span : Submodule.span K (Set.range rows) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hrows_li, Fintype.card_fin, Module.finrank_fin_fun]
  have hstep : ∀ k : ℕ, k ≤ m - s →
      ∃ S : Finset (Fin m), S.card = k ∧
        LinearIndependent K (Sum.elim (fun i : S => rows i.1) b) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, Finset.card_empty, ?_⟩
      rw [linearIndependent_sum]
      have : IsEmpty (∅ : Finset (Fin m)) := ⟨fun x => Finset.notMem_empty x.1 x.2⟩
      refine ⟨linearIndependent_empty_type, hb, ?_⟩
      rw [Set.range_eq_empty, Submodule.span_empty]
      exact disjoint_bot_left
    | succ k ih =>
      intro hk
      obtain ⟨S, hScard, hSli⟩ := ih (Nat.le_of_succ_le hk)
      let U : Submodule K (Fin m → K) :=
        Submodule.span K (Set.range (Sum.elim (fun i : S => rows i.1) b))
      have hU_finrank : Module.finrank K U = k + s := by
        rw [finrank_span_eq_card hSli, Fintype.card_sum, Fintype.card_coe, hScard, Fintype.card_fin]
      have hU_ne_top : U ≠ ⊤ := by
        intro htop
        have htop_dim : Module.finrank K U = m := by
          rw [htop, finrank_top, Module.finrank_fin_fun]
        omega
      have hex : ∃ j : Fin m, rows j ∉ U := by
        by_contra hall
        push Not at hall
        apply hU_ne_top
        rw [eq_top_iff, ← hrows_span, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hall j
      obtain ⟨j, hj_not_mem⟩ := hex
      have hj_not_S : j ∉ S := by
        intro hjS
        exact hj_not_mem (Submodule.subset_span ⟨Sum.inl ⟨j, hjS⟩, rfl⟩)
      refine ⟨insert j S, by rw [Finset.card_insert_of_notMem hj_not_S, hScard], ?_⟩
      have hopt : LinearIndependent K
          (fun o : Option (S ⊕ Fin s) =>
            Option.casesOn' o (rows j) (Sum.elim (fun i : S => rows i.1) b)) :=
        hSli.option hj_not_mem
      let φ : (insert j S : Finset (Fin m)) ⊕ Fin s → Option (S ⊕ Fin s)
        | Sum.inl ⟨a, ha⟩ =>
          if h : a = j then none
          else some (Sum.inl ⟨a, (Finset.mem_insert.mp ha).resolve_left h⟩)
        | Sum.inr t => some (Sum.inr t)
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        rcases x with ⟨a₁, _⟩ | t₁ <;> rcases y with ⟨a₂, _⟩ | t₂
        · dsimp [φ] at hxy
          split_ifs at hxy with h₁ h₂
          · subst h₁; subst h₂; rfl
          · have heq := Sum.inl.inj (Option.some.inj hxy)
            have haeq : a₁ = a₂ := congrArg Subtype.val heq
            subst haeq
            rfl
        · dsimp [φ] at hxy
          split_ifs at hxy
          cases hxy
        · dsimp [φ] at hxy
          split_ifs at hxy
          cases hxy
        · dsimp [φ] at hxy
          have heq := Sum.inr.inj (Option.some.inj hxy)
          rw [heq]
      have hcomp :
          (fun o : Option (S ⊕ Fin s) =>
            Option.casesOn' o (rows j) (Sum.elim (fun i : S => rows i.1) b)) ∘ φ =
          Sum.elim (fun i : (insert j S : Finset (Fin m)) => rows i.1) b := by
        funext x
        rcases x with ⟨a, _⟩ | t
        · dsimp [φ]
          split_ifs with h
          · simp [h]
          · rfl
        · rfl
      exact hcomp ▸ hopt.comp φ hφ_inj
  obtain ⟨S, hScard, hSli⟩ := hstep (m - s) le_rfl
  let e : Fin (m - s) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hScard)).symm
  refine ⟨fun i => (e i).1, Subtype.val_injective.comp e.injective, ?_⟩
  let eqv := Equiv.sumCongr e (Equiv.refl (Fin s))
  have hcomp : Sum.elim (fun i => rows (e i).1) b =
      (Sum.elim (fun i : S => rows i.1) b) ∘ eqv := by
    funext x
    cases x <;> rfl
  exact hcomp ▸ hSli.comp eqv eqv.injective

/-- O3 control for Node S3a: when `N.det = 0`, the row-wise Liouville lower bound
fails even when all scaled entries are algebraic integers bounded by `H`. -/
theorem o3_rowwise_liouville_needs_det_ne_zero :
    let σ : ℚ →+* ℂ := Rat.castHom ℂ
    let N : Matrix (Fin 1) (Fin 1) ℚ := 0
    let e : Fin 1 → ℕ := fun _ => 0
    let H : Fin 1 → ℝ := fun _ => 0
    (∀ x y, IsIntegral ℤ (((1 : ℕ) : ℚ) ^ e x * N x y)) ∧
    (∀ x y, NumberField.house (N x y) ≤ H x) ∧
    ¬ (1 ≤ ((1 : ℕ) : ℝ) ^ (∑ x, e x) * ‖σ N.det‖ *
        (((Fintype.card (Fin 1)).factorial : ℝ) * ∏ x, (((1 : ℕ) : ℝ) ^ e x * H x)) ^
          (Module.finrank ℚ ℚ - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simpa using (isIntegral_zero : IsIntegral ℤ (0 : ℚ))
  · intro x y
    have h0 : NumberField.house (0 : ℚ) = 0 := by
      simpa using (NumberField.house_intCast (K := ℚ) 0)
    simp [h0]
  · norm_num [Matrix.det_zero]

/-- O3 control for Node S3d: when `Matrix.of rows` has zero determinant, no row
selection completes `b` to a linearly independent family. -/
theorem o3_exists_completion_needs_det_ne_zero :
    let b : Fin 0 → Fin 1 → ℚ := Fin.elim0
    let rows : Fin 1 → Fin 1 → ℚ := 0
    LinearIndependent ℚ b ∧
    ¬ ∃ sel : Fin (1 - 0) → Fin 1, Function.Injective sel ∧
        LinearIndependent ℚ (Sum.elim (fun i => rows (sel i)) b) := by
  refine ⟨linearIndependent_empty_type, ?_⟩
  rintro ⟨sel, -, hli⟩
  have hne := hli.ne_zero (Sum.inl (0 : Fin (1 - 0)))
  simp at hne

end PiTower.Staging.W27S3ADRowwiseLiouvilleAndExchange
