import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import PiTower.Verified.FrozenRound3
import PiTower.Verified.FrozenRound4
import PiTower.Verified.RationalTowers

/-!
# Double-Lock Real Super-Root Schanuel Barrier (`PiTower.Verified.RealSuperRootBarrier`)

Establishes the real half of the double-lock barrier for height-4 power towers:

1. **Exact Uniqueness of Real Fourth Super-Roots (`existsUnique_superroot_in_three_four`):**
   `x ↦ PiTower.FrozenRound4.tetration x 4` is strictly increasing and continuous on `[3, 4]`,
   so every integer `N` strictly between `tetration 3 4` and `tetration 4 4` has a unique real
   fourth super-root `t ∈ (3, 4)` satisfying `tetration t 4 = N`.
2. **Schanuel-Conditional Transcendence & Exact Zero-Predimension (`superroot_schanuel_transcendental`):**
   For any non-integer real `t > 1` with `tetration t 4 = N` (`N ≥ 2`), assuming Schanuel's
   statement (`PiTower.FrozenRound3.SchanuelAt`) on the five sub-tuples of
   `y = ![Real.log t, t * Real.log t, tetration t 2 * Real.log t, tetration t 3 * Real.log t]`
   of lengths `2, 3, 4` (`![y 0, y 1]`, `![y 0, y 1, y 2]`, `y`, `![y 0, y 2, y 3]`,
   `![y 0, y 1, y 3]` — all instances of `RealSchanuel`):
   - `LinearIndependent ℚ y`,
   - `Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range y ∪ Set.range (Real.exp ∘ y))) = 4`
     (exact Zilber predimension `δ = 4 - 4 = 0`, zero Schanuel contradiction),
   - `AlgebraicIndependent ℚ ![Real.log t, t, tetration t 2, tetration t 3]`, and
   - `Transcendental ℚ t`.
-/

namespace PiTower.RealSuperRootBarrier

open scoped Cardinal Polynomial

/-! ## Section 1: Monotonicity, Continuity & Unique Fourth Super-Roots in `(3, 4)` -/

/-- The `FrozenRound4` and `FrozenRound3` tetration definitions agree identically. -/
theorem tetration_r4_eq_r3 (x : ℝ) (h : ℕ) :
    PiTower.FrozenRound4.tetration x h = PiTower.FrozenRound3.tetration x h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [PiTower.FrozenRound4.tetration, PiTower.FrozenRound3.tetration, ih]

theorem tetration_one (x : ℝ) : PiTower.FrozenRound4.tetration x 1 = x := by
  simp [PiTower.FrozenRound4.tetration]

theorem tetration_two (x : ℝ) : PiTower.FrozenRound4.tetration x 2 = x ^ x := by
  simp [PiTower.FrozenRound4.tetration]

theorem tetration_three (x : ℝ) : PiTower.FrozenRound4.tetration x 3 = x ^ (x ^ x) := by
  simp [PiTower.FrozenRound4.tetration]

theorem tetration_four (x : ℝ) : PiTower.FrozenRound4.tetration x 4 = x ^ (x ^ (x ^ x)) := by
  simp [PiTower.FrozenRound4.tetration]

theorem one_le_tetration_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    ∀ h : ℕ, 1 ≤ PiTower.FrozenRound4.tetration x h
  | 0 => le_rfl
  | h + 1 => by
    simp only [PiTower.FrozenRound4.tetration]
    exact Real.one_le_rpow hx (le_trans zero_le_one (one_le_tetration_of_one_le hx h))

theorem one_lt_tetration_of_one_lt {x : ℝ} (hx : 1 < x) :
    ∀ h : ℕ, 1 ≤ h → 1 < PiTower.FrozenRound4.tetration x h
  | 0, hh => absurd hh (by decide)
  | 1, _ => by simpa [tetration_one] using hx
  | h + 2, _ => by
    have hpos : 0 < PiTower.FrozenRound4.tetration x (h + 1) :=
      lt_trans zero_lt_one (one_lt_tetration_of_one_lt hx (h + 1) (Nat.succ_pos h))
    simp only [PiTower.FrozenRound4.tetration]
    exact Real.one_lt_rpow hx hpos

theorem lt_tetration_two_of_one_lt {x : ℝ} (hx : 1 < x) :
    x < PiTower.FrozenRound4.tetration x 2 := by
  rw [tetration_two]
  conv_lhs => rw [← Real.rpow_one x]
  exact Real.rpow_lt_rpow_of_exponent_lt hx hx

theorem tetration_lt_succ {x : ℝ} (hx : 1 < x) :
    ∀ h : ℕ, PiTower.FrozenRound4.tetration x h < PiTower.FrozenRound4.tetration x (h + 1)
  | 0 => by simpa [PiTower.FrozenRound4.tetration] using hx
  | h + 1 => by
    simp only [PiTower.FrozenRound4.tetration]
    exact Real.rpow_lt_rpow_of_exponent_lt hx (tetration_lt_succ hx h)

theorem exp_tetration_mul_log {t : ℝ} (ht : 0 < t) (h : ℕ) :
    Real.exp (PiTower.FrozenRound4.tetration t h * Real.log t) =
      PiTower.FrozenRound4.tetration t (h + 1) := by
  simp only [PiTower.FrozenRound4.tetration]
  rw [Real.rpow_def_of_pos ht, mul_comm]

theorem tetration_strictMonoOn_Ici_one :
    ∀ h : ℕ, 1 ≤ h → StrictMonoOn (fun x : ℝ => PiTower.FrozenRound4.tetration x h) (Set.Ici 1)
  | 0, hh => absurd hh (by decide)
  | 1, _ => by
    intro x _ y _ hxy
    simpa [tetration_one] using hxy
  | h + 2, _ => by
    intro x hx y hy hxy
    have ih := tetration_strictMonoOn_Ici_one (h + 1) (Nat.succ_pos h) hx hy hxy
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hy_gt1 : (1 : ℝ) < y := lt_of_le_of_lt hx hxy
    have htx_pos : 0 < PiTower.FrozenRound4.tetration x (h + 1) :=
      lt_of_lt_of_le zero_lt_one (one_le_tetration_of_one_le hx (h + 1))
    simp only [PiTower.FrozenRound4.tetration]
    calc x ^ PiTower.FrozenRound4.tetration x (h + 1)
        < y ^ PiTower.FrozenRound4.tetration x (h + 1) :=
          Real.rpow_lt_rpow hx_pos.le hxy htx_pos
      _ < y ^ PiTower.FrozenRound4.tetration y (h + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt hy_gt1 ih

theorem continuousOn_tetration_Ioi_zero :
    ∀ h : ℕ, ContinuousOn (fun x : ℝ => PiTower.FrozenRound4.tetration x h) (Set.Ioi 0)
  | 0 => continuousOn_const
  | h + 1 => by
    have ih := continuousOn_tetration_Ioi_zero h
    refine ContinuousOn.rpow continuousOn_id ih ?_
    intro x hx
    exact Or.inl (ne_of_gt hx)

theorem tetration_four_strictMonoOn_three_four :
    StrictMonoOn (fun x : ℝ => PiTower.FrozenRound4.tetration x 4) (Set.Icc 3 4) := by
  refine (tetration_strictMonoOn_Ici_one 4 (by decide)).mono ?_
  intro x hx
  exact le_trans (by norm_num : (1 : ℝ) ≤ 3) hx.1

theorem tetration_four_continuousOn_three_four :
    ContinuousOn (fun x : ℝ => PiTower.FrozenRound4.tetration x 4) (Set.Icc 3 4) := by
  refine (continuousOn_tetration_Ioi_zero 4).mono ?_
  intro x hx
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hx.1

theorem three_lt_tetration_three_four :
    (3 : ℝ) < PiTower.FrozenRound4.tetration 3 4 := by
  have h3 : (1 : ℝ) < (3 : ℝ) := by norm_num
  have h12 : (3 : ℝ) < PiTower.FrozenRound4.tetration 3 2 := by
    simpa [tetration_one] using tetration_lt_succ h3 1
  have h23 : PiTower.FrozenRound4.tetration 3 2 < PiTower.FrozenRound4.tetration 3 3 :=
    tetration_lt_succ h3 2
  have h34 : PiTower.FrozenRound4.tetration 3 3 < PiTower.FrozenRound4.tetration 3 4 :=
    tetration_lt_succ h3 3
  exact lt_trans (lt_trans h12 h23) h34

/-- **Exact Uniqueness of Real Fourth Super-Roots in `(3, 4)`:**
For every integer `N` strictly between `tetration 3 4` and `tetration 4 4`, there exists a unique
real number `t ∈ (3, 4)` with `tetration t 4 = N`. -/
theorem existsUnique_superroot_in_three_four (N : ℤ)
    (h3 : PiTower.FrozenRound4.tetration 3 4 < (N : ℝ))
    (h4 : (N : ℝ) < PiTower.FrozenRound4.tetration 4 4) :
    ∃! t : ℝ, 3 < t ∧ t < 4 ∧ PiTower.FrozenRound4.tetration t 4 = (N : ℝ) := by
  have hcont := tetration_four_continuousOn_three_four
  have hmono := tetration_four_strictMonoOn_three_four
  have hmem : (N : ℝ) ∈ Set.Icc (PiTower.FrozenRound4.tetration 3 4)
      (PiTower.FrozenRound4.tetration 4 4) := ⟨h3.le, h4.le⟩
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4) hcont hmem
  have ht3 : 3 < t := by
    refine lt_of_le_of_ne ht_icc.1 ?_
    intro h
    rw [← h] at ht_eq
    linarith
  have ht4 : t < 4 := by
    refine lt_of_le_of_ne ht_icc.2 ?_
    intro h
    rw [h] at ht_eq
    linarith
  refine ⟨t, ⟨ht3, ht4, ht_eq⟩, ?_⟩
  rintro s ⟨hs3, hs4, hs_eq⟩
  exact hmono.injOn ⟨hs3.le, hs4.le⟩ ht_icc (hs_eq.trans ht_eq.symm)

/-! ## Section 2: Real Transcendence-Degree & Algebraic-Independence Utilities -/

/-- If `K := IntermediateField.adjoin ℚ (Set.range f)` for `f : Fin m → ℝ` has transcendence
degree at least `m`, then `f` is algebraically independent over `ℚ`. -/
theorem algIndep_of_card_le_trdeg_adjoin_real {m : ℕ} (f : Fin m → ℝ)
    (hle : (m : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range f))) :
    AlgebraicIndependent ℚ f := by
  let K := IntermediateField.adjoin ℚ (Set.range f)
  let fK : Fin m → K := fun i => ⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hrange : (IntermediateField.adjoin ℚ (Set.range fK) : IntermediateField ℚ K) = ⊤ := by
    ext ⟨x, hx⟩
    simp only [IntermediateField.mem_top, iff_true]
    have hsub : K ≤ (IntermediateField.adjoin ℚ (Set.range fK)).map K.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      exact ⟨fK i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩
    obtain ⟨⟨y, hy⟩, hy_mem, hy_eq⟩ := hsub hx
    have hxy : (⟨y, hy⟩ : K) = ⟨x, hx⟩ := Subtype.ext hy_eq
    rwa [← hxy]
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range fK)) K := by
    constructor
    intro x
    have hx_mem : x ∈ IntermediateField.adjoin ℚ (Set.range fK) := by
      rw [hrange]; trivial
    rw [IntermediateField.mem_adjoin_iff_div] at hx_mem
    rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
    by_cases hb0 : b = 0
    · simp [hb0, isAlgebraic_zero]
    · have ha_alg : IsAlgebraic (Algebra.adjoin ℚ (Set.range fK)) a :=
        isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range fK)) (A := K) ⟨a, ha⟩
      have hbinv_alg : IsAlgebraic (Algebra.adjoin ℚ (Set.range fK)) b⁻¹ := by
        refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - 1, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun p : Polynomial (Algebra.adjoin ℚ (Set.range fK)) => p.coeff 0) h0
          simp at h1
        · simp [hb0]
      simpa [div_eq_mul_inv] using ha_alg.mul hbinv_alg
  have hle' : #(Fin m) ≤ Algebra.trdeg ℚ K := by simpa using hle
  have hbasis : IsTranscendenceBasis ℚ fK :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ fK hle'
  exact hbasis.1.map' (f := K.val) K.val.injective

/-- Adjoining a real number `α` that is algebraic over `IntermediateField.adjoin ℚ s` does not
increase transcendence degree over `ℚ`. -/
theorem trdeg_adjoin_insert_le_of_isAlgebraic_adjoin {s : Set ℝ} {α : ℝ}
    (hα : IsAlgebraic (IntermediateField.adjoin ℚ s) α) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert α s)) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s) := by
  let K := IntermediateField.adjoin ℚ s
  let L := IntermediateField.adjoin ℚ (insert α s)
  have hKL : K ≤ L := IntermediateField.adjoin.mono ℚ _ _ (Set.subset_insert α s)
  let ι : K →ₐ[ℚ] L := IntermediateField.inclusion hKL
  let _ : Algebra K L := ι.toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr
    (IntermediateField.inclusion_injective hKL)
  have htr_add := trdeg_add_eq (A := L) ℚ K
  have halg_KL : Algebra.IsAlgebraic K L := by
    have hα_mem_L : α ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert α s)
    have hα_alg_K : IsAlgebraic K (⟨α, hα_mem_L⟩ : L) := by
      rcases hα with ⟨p, hp, hpeval⟩
      refine ⟨p, hp, ?_⟩
      apply L.val.injective
      have hval_eq :
          L.val (Polynomial.aeval (⟨α, hα_mem_L⟩ : L) p) = Polynomial.aeval α p := by
        simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [map_mul, map_pow]
        rfl
      change L.val (Polynomial.aeval (⟨α, hα_mem_L⟩ : L) p) = L.val 0
      rw [hval_eq, hpeval, map_zero]
    have hsub : L ≤ ((IntermediateField.adjoin K {(⟨α, hα_mem_L⟩ : L)}).restrictScalars ℚ).map L.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rcases hy with hy_eq | hys
      · rw [hy_eq]
        exact ⟨⟨α, hα_mem_L⟩,
          IntermediateField.subset_adjoin K _ (Set.mem_singleton _), rfl⟩
      · refine ⟨ι ⟨y, IntermediateField.subset_adjoin ℚ s hys⟩, ?_, rfl⟩
        exact IntermediateField.algebraMap_mem _ (⟨y, IntermediateField.subset_adjoin ℚ s hys⟩ : K)
    have htop : IntermediateField.adjoin K {(⟨α, hα_mem_L⟩ : L)} = ⊤ := by
      ext ⟨y, hy⟩
      simp only [IntermediateField.mem_top, iff_true]
      obtain ⟨z, hz, hzy⟩ := hsub hy
      have : z = ⟨y, hy⟩ := Subtype.ext hzy
      rwa [← this]
    have halg_adj : Algebra.IsAlgebraic K (IntermediateField.adjoin K {(⟨α, hα_mem_L⟩ : L)}) :=
      IntermediateField.isAlgebraic_adjoin_simple hα_alg_K.isIntegral
    constructor
    intro x
    have hx : x ∈ IntermediateField.adjoin K {(⟨α, hα_mem_L⟩ : L)} := by
      rw [htop]; trivial
    rcases halg_adj.isAlgebraic ⟨x, hx⟩ with ⟨p, hp, hpeval⟩
    refine ⟨p, hp, ?_⟩
    have hmap := Polynomial.aeval_algHom_apply
      (IntermediateField.val (IntermediateField.adjoin K {(⟨α, hα_mem_L⟩ : L)})) ⟨x, hx⟩ p
    simpa [hpeval] using hmap
  have htr_zero : Algebra.trdeg K L = 0 := trdeg_eq_zero
  rw [htr_zero, add_zero] at htr_add
  exact htr_add.symm.le

/-- Algebraic dependence over `IntermediateField.adjoin ℚ s₁` lifts to any larger generating set `s₂`. -/
theorem isAlgebraic_adjoin_mono {s₁ s₂ : Set ℝ} {α : ℝ} (hsub : s₁ ⊆ s₂)
    (hα : IsAlgebraic (IntermediateField.adjoin ℚ s₁) α) :
    IsAlgebraic (IntermediateField.adjoin ℚ s₂) α := by
  let K₁ := IntermediateField.adjoin ℚ s₁
  let K₂ := IntermediateField.adjoin ℚ s₂
  have hle : K₁ ≤ K₂ := IntermediateField.adjoin.mono ℚ _ _ hsub
  let ι : K₁ →+* K₂ := (IntermediateField.inclusion hle).toRingHom
  have hι_inj : Function.Injective ι := IntermediateField.inclusion_injective hle
  rcases hα with ⟨p, hp, hpeval⟩
  refine ⟨p.map ι, (Polynomial.map_ne_zero_iff hι_inj).mpr hp, ?_⟩
  have heq : Polynomial.aeval α (p.map ι) = Polynomial.aeval α p := by
    simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  rw [heq, hpeval]

/-- Scaling a `ℚ`-linearly independent real tuple by a nonzero real constant preserves independence. -/
theorem linearIndependent_mul_right_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hv : LinearIndependent ℚ v) :
    LinearIndependent ℚ (fun i => v i * c) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  apply hv g
  have hfac : (∑ i, g i • v i) * c = 0 := by
    rw [Finset.sum_mul]
    simpa [Rat.smul_def, mul_assoc] using hg
  exact (mul_eq_zero.mp hfac).resolve_right hc

/-! ## Section 3: Rational-Exponent Algebraic Identities & Linear-Independence Exclusion -/

private def intPosPart (p : ℤ) : ℕ := p.toNat
private def intNegPart (p : ℤ) : ℕ := (-p).toNat

private theorem rat_mul_den (a : ℚ) : (a.den : ℚ) * a = (a.num : ℚ) := by
  have h : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  conv_lhs =>
    rhs
    rw [← Rat.num_div_den a]
  field_simp [h]

private theorem intPosPart_sub_intNegPart (p : ℤ) :
    (intPosPart p : ℤ) - (intNegPart p : ℤ) = p := by
  unfold intPosPart intNegPart
  omega

private theorem zpow_eq_div_pos_neg {x : ℝ} (hx : x ≠ 0) (p : ℤ) :
    x ^ p = x ^ (intPosPart p) / x ^ (intNegPart p) := by
  conv_lhs => rw [← intPosPart_sub_intNegPart p]
  rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast]

private theorem rpow_mul_nat_eq_zpow {x : ℝ} (hx : 0 < x) {q : ℕ} {a : ℚ} {p : ℤ}
    (hqa : (q : ℚ) * a = (p : ℚ)) :
    (x ^ (a : ℝ)) ^ q = x ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, mul_comm]
  have hqaR : (q : ℝ) * (a : ℝ) = (p : ℝ) := by exact_mod_cast hqa
  rw [hqaR, Real.rpow_intCast]

private theorem rpow_mul_linear_pow {t : ℝ} (ht : 0 < t) {q : ℕ} {a b : ℚ} {p₁ p₂ : ℤ}
    (hqa : (q : ℚ) * a = (p₁ : ℚ)) (hqb : (q : ℚ) * b = (p₂ : ℚ)) :
    (t ^ ((a : ℝ) + (b : ℝ) * t)) ^ q = t ^ p₁ * (t ^ t) ^ p₂ := by
  rw [Real.rpow_add ht, mul_pow, rpow_mul_nat_eq_zpow ht hqa]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have hqbR : (q : ℝ) * (b : ℝ) = (p₂ : ℝ) := by exact_mod_cast hqb
  have hexp : (b : ℝ) * t * (q : ℝ) = t * (p₂ : ℝ) := by
    calc (b : ℝ) * t * (q : ℝ) = ((q : ℝ) * (b : ℝ)) * t := by ring
      _ = (p₂ : ℝ) * t := by rw [hqbR]
      _ = t * (p₂ : ℝ) := by ring
  rw [hexp, Real.rpow_mul ht.le, Real.rpow_intCast]

private theorem rpow_mul_affine_three_pow {t : ℝ} (ht : 0 < t) {q : ℕ} {a b c : ℚ}
    {p₁ p₂ p₃ : ℤ} (hqa : (q : ℚ) * a = (p₁ : ℚ)) (hqb : (q : ℚ) * b = (p₂ : ℚ))
    (hqc : (q : ℚ) * c = (p₃ : ℚ)) :
    (t ^ ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * (t ^ t))) ^ q =
      t ^ p₁ * (t ^ t) ^ p₂ * (t ^ (t ^ t)) ^ p₃ := by
  rw [Real.rpow_add ht, mul_pow, rpow_mul_linear_pow ht hqa hqb]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have hqcR : (q : ℝ) * (c : ℝ) = (p₃ : ℝ) := by exact_mod_cast hqc
  have hexp : (c : ℝ) * (t ^ t) * (q : ℝ) = (t ^ t) * (p₃ : ℝ) := by
    calc (c : ℝ) * (t ^ t) * (q : ℝ) = ((q : ℝ) * (c : ℝ)) * (t ^ t) := by ring
      _ = (p₃ : ℝ) * (t ^ t) := by rw [hqcR]
      _ = (t ^ t) * (p₃ : ℝ) := by ring
  rw [hexp, Real.rpow_mul ht.le, Real.rpow_intCast]

/-- Step A helper: under `SchanuelAt ![log t, tetration t 2 * log t, tetration t 3 * log t]`,
no non-integer rational `t > 1` satisfies `tetration t 4 = N` (`N ≥ 2`). -/
private theorem not_rat_of_superroot {t : ℝ} {N : ℤ} (ht1 : 1 < t)
    (ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ)) (hN2 : 2 ≤ N)
    (htet4 : PiTower.FrozenRound4.tetration t 4 = (N : ℝ))
    (hS023 : PiTower.FrozenRound3.SchanuelAt
      ![Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
        PiTower.FrozenRound4.tetration t 3 * Real.log t]) :
    ¬ ∃ r : ℚ, (r : ℝ) = t := by
  rintro ⟨r, rfl⟩
  have hr1 : (1 : ℚ) < r := by exact_mod_cast ht1
  have hr_nonint : ¬ ∃ m : ℤ, r = (m : ℚ) := by
    rintro ⟨m, hm⟩
    exact ht_nonint ⟨m, by exact_mod_cast hm⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_trans zero_lt_one ht1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hlogN : Real.log (N : ℝ) = PiTower.FrozenRound4.tetration (r : ℝ) 3 * Real.log (r : ℝ) := by
    rw [tetration_four, Real.rpow_def_of_pos hr_pos, mul_comm] at htet4
    have h1 := congrArg Real.log htet4
    rw [Real.log_exp] at h1
    simpa [tetration_three] using h1.symm
  have hS_r : PiTower.FrozenRound3.SchanuelAt
      ![Real.log (r : ℝ), (r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ), Real.log (N : ℝ)] := by
    simpa [tetration_two, hlogN] using hS023
  have hne : PiTower.FrozenRound3.tetration (r : ℝ) 4 ≠ (N : ℝ) :=
    PiTower.RationalTowers.t2_2 r hr1 hr_nonint N hN2 hS_r
  rw [← tetration_r4_eq_r3] at hne
  exact hne htet4

/-- Step B helper: once `t ∉ ℚ`, Schanuel on `![y 0, y 1]`, `![y 0, y 1, y 2]`, and `y`
forces `Transcendental ℚ t`. -/
private theorem transcendental_of_superroot_not_rat {t : ℝ} {N : ℤ} (ht1 : 1 < t)
    (ht_not_rat : ¬ ∃ r : ℚ, (r : ℝ) = t)
    (htet4 : PiTower.FrozenRound4.tetration t 4 = (N : ℝ))
    (hS2 : PiTower.FrozenRound3.SchanuelAt ![Real.log t, t * Real.log t])
    (hS3 : PiTower.FrozenRound3.SchanuelAt
      ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t])
    (hS4 : PiTower.FrozenRound3.SchanuelAt
      ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
        PiTower.FrozenRound4.tetration t 3 * Real.log t]) :
    Transcendental ℚ t := by
  intro ht_alg
  have ht_pos : 0 < t := lt_trans zero_lt_one ht1
  have hlogt_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hexp0 : Real.exp (Real.log t) = t := Real.exp_log ht_pos
  have hexp1 : Real.exp (t * Real.log t) = PiTower.FrozenRound4.tetration t 2 := by
    simpa [tetration_one] using exp_tetration_mul_log ht_pos 1
  have hexp2 : Real.exp (PiTower.FrozenRound4.tetration t 2 * Real.log t) =
      PiTower.FrozenRound4.tetration t 3 := exp_tetration_mul_log ht_pos 2
  have hexp3 : Real.exp (PiTower.FrozenRound4.tetration t 3 * Real.log t) = (N : ℝ) := by
    rw [← htet4]
    exact exp_tetration_mul_log ht_pos 3
  -- 1. `LinearIndependent ℚ ![1, t]`
  have hlin1 : LinearIndependent ℚ (![(1 : ℝ), t]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * t = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply ht_not_rat
      refine ⟨-(g 0 / g 1), ?_⟩
      have hneR : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast
      field_simp [hneR]
      linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact Rat.cast_eq_zero.mp hsum
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hlin_y2 : LinearIndependent ℚ ![Real.log t, t * Real.log t] := by
    have h := linearIndependent_mul_right_of_ne_zero hlogt_ne hlin1
    convert h using 1
    ext i; fin_cases i <;> simp
  -- 2. `tetration t 2 ∉ span_ℚ(1, t)` (otherwise `SchanuelAt y₂` gives `2 ≤ 1`).
  have hlin2 : LinearIndependent ℚ (![(1 : ℝ), t, PiTower.FrozenRound4.tetration t 2]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * t + (g 2 : ℝ) * PiTower.FrozenRound4.tetration t 2 = 0 := by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
    have hg2 : g 2 = 0 := by
      by_contra hne
      have hneR : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      have ht2_eq : PiTower.FrozenRound4.tetration t 2 =
          (-((g 0 : ℝ) / (g 2 : ℝ))) + (-((g 1 : ℝ) / (g 2 : ℝ))) * t := by
        field_simp [hneR]; linarith
      let L := IntermediateField.adjoin ℚ (insert t (Set.range ![Real.log t]))
      have ht_mem : t ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
      have hlog_mem : Real.log t ∈ L :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
      have ht2_mem : PiTower.FrozenRound4.tetration t 2 ∈ L := by
        rw [ht2_eq]
        exact L.add_mem (L.neg_mem (L.div_mem (L.algebraMap_mem (g 0)) (L.algebraMap_mem (g 2))))
          (L.mul_mem (L.neg_mem (L.div_mem (L.algebraMap_mem (g 1)) (L.algebraMap_mem (g 2)))) ht_mem)
      have hsub : IntermediateField.adjoin ℚ
          (Set.range ![Real.log t, t * Real.log t] ∪
            Set.range fun i => Real.exp (![Real.log t, t * Real.log t] i)) ≤ L := by
        rw [IntermediateField.adjoin_le_iff]
        rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · fin_cases i
          · exact hlog_mem
          · exact L.mul_mem ht_mem hlog_mem
        · fin_cases i
          · simpa [hexp0] using ht_mem
          · simpa [hexp1] using ht2_mem
      have htr_le1 : Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range ![Real.log t, t * Real.log t] ∪
              Set.range fun i => Real.exp (![Real.log t, t * Real.log t] i))) ≤
          ((1 : ℕ) : Cardinal) := by
        have hm := trdeg_le_of_injective (IntermediateField.inclusion hsub)
          (IntermediateField.inclusion_injective hsub)
        exact hm.trans
          ((PiTower.RationalTowers.trdeg_adjoin_insert_le_of_isAlgebraic ht_alg _).trans
            (PiTower.RationalTowers.trdeg_adjoin_range_real_le ![Real.log t]))
      have h21 : ((2 : ℕ) : Cardinal) ≤ ((1 : ℕ) : Cardinal) := (hS2 hlin_y2).trans htr_le1
      have h21_nat : (2 : ℕ) ≤ 1 := by exact_mod_cast h21
      omega
    rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hsum
    have h01 := (Fintype.linearIndependent_iff.mp hlin1) ![g 0, g 1] (by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hsum)
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hg2
  have hlin_y3 : LinearIndependent ℚ
      ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t] := by
    have h := linearIndependent_mul_right_of_ne_zero hlogt_ne hlin2
    convert h using 1
    ext i; fin_cases i <;> simp
  -- 3. `tetration t 3 ∉ span_ℚ(1, t, tetration t 2)` (otherwise `SchanuelAt y₃` gives `3 ≤ 2`).
  have hlin3 : LinearIndependent ℚ
      (![(1 : ℝ), t, PiTower.FrozenRound4.tetration t 2, PiTower.FrozenRound4.tetration t 3]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * t + (g 2 : ℝ) * PiTower.FrozenRound4.tetration t 2 +
        (g 3 : ℝ) * PiTower.FrozenRound4.tetration t 3 = 0 := by
      simpa [Fin.sum_univ_four, Rat.smul_def, add_assoc] using hg
    have hg3 : g 3 = 0 := by
      by_contra hne
      have hneR : (g 3 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      have ht3_eq : PiTower.FrozenRound4.tetration t 3 =
          (-((g 0 : ℝ) / (g 3 : ℝ))) + (-((g 1 : ℝ) / (g 3 : ℝ))) * t +
            (-((g 2 : ℝ) / (g 3 : ℝ))) * PiTower.FrozenRound4.tetration t 2 := by
        field_simp [hneR]; linarith
      let s := Set.range ![Real.log t, PiTower.FrozenRound4.tetration t 2]
      let L := IntermediateField.adjoin ℚ (insert t s)
      have ht_mem : t ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
      have hlog_mem : Real.log t ∈ L :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
      have ht2_mem : PiTower.FrozenRound4.tetration t 2 ∈ L :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
      have ht3_mem : PiTower.FrozenRound4.tetration t 3 ∈ L := by
        rw [ht3_eq]
        exact L.add_mem
          (L.add_mem
            (L.neg_mem (L.div_mem (L.algebraMap_mem (g 0)) (L.algebraMap_mem (g 3))))
            (L.mul_mem (L.neg_mem (L.div_mem (L.algebraMap_mem (g 1)) (L.algebraMap_mem (g 3)))) ht_mem))
          (L.mul_mem (L.neg_mem (L.div_mem (L.algebraMap_mem (g 2)) (L.algebraMap_mem (g 3)))) ht2_mem)
      have hsub : IntermediateField.adjoin ℚ
          (Set.range ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t] ∪
            Set.range fun i => Real.exp
              (![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t] i)) ≤ L := by
        rw [IntermediateField.adjoin_le_iff]
        rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · fin_cases i
          · exact hlog_mem
          · exact L.mul_mem ht_mem hlog_mem
          · exact L.mul_mem ht2_mem hlog_mem
        · fin_cases i
          · simpa [hexp0] using ht_mem
          · simpa [hexp1] using ht2_mem
          · simpa [hexp2] using ht3_mem
      have htr_le2 : Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t] ∪
              Set.range fun i => Real.exp
                (![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t] i))) ≤
          ((2 : ℕ) : Cardinal) := by
        have hm := trdeg_le_of_injective (IntermediateField.inclusion hsub)
          (IntermediateField.inclusion_injective hsub)
        exact hm.trans
          ((PiTower.RationalTowers.trdeg_adjoin_insert_le_of_isAlgebraic ht_alg s).trans
            (PiTower.RationalTowers.trdeg_adjoin_range_real_le
              ![Real.log t, PiTower.FrozenRound4.tetration t 2]))
      have h32 : ((3 : ℕ) : Cardinal) ≤ ((2 : ℕ) : Cardinal) := (hS3 hlin_y3).trans htr_le2
      have h32_nat : (3 : ℕ) ≤ 2 := by exact_mod_cast h32
      omega
    rw [hg3, Rat.cast_zero, zero_mul, add_zero] at hsum
    have h012 := (Fintype.linearIndependent_iff.mp hlin2) ![g 0, g 1, g 2] (by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hsum)
    intro i; fin_cases i
    · exact h012 0
    · exact h012 1
    · exact h012 2
    · exact hg3
  have hlin_y4 : LinearIndependent ℚ
      ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
        PiTower.FrozenRound4.tetration t 3 * Real.log t] := by
    have h := linearIndependent_mul_right_of_ne_zero hlogt_ne hlin3
    convert h using 1
    ext i; fin_cases i <;> simp
  -- 4. `SchanuelAt y` now forces `4 ≤ 3` because `t` is algebraic over `ℚ` and `exp(y 3) = N ∈ ℚ`.
  let s := Set.range ![Real.log t, PiTower.FrozenRound4.tetration t 2, PiTower.FrozenRound4.tetration t 3]
  let L := IntermediateField.adjoin ℚ (insert t s)
  have ht_mem : t ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hlog_mem : Real.log t ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have ht2_mem : PiTower.FrozenRound4.tetration t 2 ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  have ht3_mem : PiTower.FrozenRound4.tetration t 3 ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨2, rfl⟩)
  have hsub : IntermediateField.adjoin ℚ
      (Set.range ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
        PiTower.FrozenRound4.tetration t 3 * Real.log t] ∪
        Set.range fun i => Real.exp
          (![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
            PiTower.FrozenRound4.tetration t 3 * Real.log t] i)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hlog_mem
      · exact L.mul_mem ht_mem hlog_mem
      · exact L.mul_mem ht2_mem hlog_mem
      · exact L.mul_mem ht3_mem hlog_mem
    · fin_cases i
      · simpa [hexp0] using ht_mem
      · simpa [hexp1] using ht2_mem
      · simpa [hexp2] using ht3_mem
      · simp [hexp3]
  have htr_le3 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
          PiTower.FrozenRound4.tetration t 3 * Real.log t] ∪
          Set.range fun i => Real.exp
            (![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
              PiTower.FrozenRound4.tetration t 3 * Real.log t] i))) ≤
      ((3 : ℕ) : Cardinal) := by
    have hm := trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion_injective hsub)
    exact hm.trans
      ((PiTower.RationalTowers.trdeg_adjoin_insert_le_of_isAlgebraic ht_alg s).trans
        (PiTower.RationalTowers.trdeg_adjoin_range_real_le
          ![Real.log t, PiTower.FrozenRound4.tetration t 2, PiTower.FrozenRound4.tetration t 3]))
  have h43 : ((4 : ℕ) : Cardinal) ≤ ((3 : ℕ) : Cardinal) := (hS4 hlin_y4).trans htr_le3
  have h43_nat : (4 : ℕ) ≤ 3 := by exact_mod_cast h43
  omega

/-- Step C helper: for transcendental `t > 1` with `tetration t 4 = N` (`N ≥ 2`),
`SchanuelAt ![y 0, y 1, y 3]` excludes `tetration t 2 ∈ span_ℚ(1, t)`. -/
private theorem not_tet2_mem_span_one_t {t : ℝ} {N : ℤ} (ht1 : 1 < t)
    (ht_trans : Transcendental ℚ t)
    (htet4 : PiTower.FrozenRound4.tetration t 4 = (N : ℝ))
    (hS013 : PiTower.FrozenRound3.SchanuelAt
      ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 3 * Real.log t]) :
    ¬ ∃ a b : ℚ, PiTower.FrozenRound4.tetration t 2 = (a : ℝ) + (b : ℝ) * t := by
  rintro ⟨a, b, ht2_eq⟩
  have ht_pos : 0 < t := lt_trans zero_lt_one ht1
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have ht2_gt_t : t < PiTower.FrozenRound4.tetration t 2 := lt_tetration_two_of_one_lt ht1
  have ht2_pos : 0 < PiTower.FrozenRound4.tetration t 2 := lt_trans ht_pos ht2_gt_t
  have ht3_pos : 0 < PiTower.FrozenRound4.tetration t 3 :=
    lt_trans zero_lt_one (one_lt_tetration_of_one_lt ht1 3 (by decide))
  have hα_eq : (a : ℝ) + (b : ℝ) * t = t ^ t := by
    rw [← tetration_two]; exact ht2_eq.symm
  have hα_pos : 0 < (a : ℝ) + (b : ℝ) * t := by rw [← ht2_eq]; exact ht2_pos
  -- Clear denominators of `a` and `b`.
  let q : ℕ := a.den * b.den
  let p₁ : ℤ := a.num * (b.den : ℤ)
  let p₂ : ℤ := b.num * (a.den : ℤ)
  have hq_pos : 0 < q := Nat.mul_pos a.pos b.pos
  have hqa : (q : ℚ) * a = (p₁ : ℚ) := by
    dsimp only [q, p₁]
    push_cast
    calc (a.den : ℚ) * (b.den : ℚ) * a = ((a.den : ℚ) * a) * (b.den : ℚ) := by ring
      _ = (a.num : ℚ) * (b.den : ℚ) := by rw [rat_mul_den a]
  have hqb : (q : ℚ) * b = (p₂ : ℚ) := by
    dsimp only [q, p₂]
    push_cast
    calc (a.den : ℚ) * (b.den : ℚ) * b = ((b.den : ℚ) * b) * (a.den : ℚ) := by ring
      _ = (b.num : ℚ) * (a.den : ℚ) := by rw [rat_mul_den b]
  -- Exact algebraic relation `(tetration t 3)^q * t^{p₁⁻} * (a + b t)^{p₂⁻} = t^{p₁⁺} * (a + b t)^{p₂⁺}`.
  have hid : (PiTower.FrozenRound4.tetration t 3) ^ q *
      t ^ (intNegPart p₁) * ((a : ℝ) + (b : ℝ) * t) ^ (intNegPart p₂) =
      t ^ (intPosPart p₁) * ((a : ℝ) + (b : ℝ) * t) ^ (intPosPart p₂) := by
    have hpow : (PiTower.FrozenRound4.tetration t 3) ^ q = t ^ p₁ * ((a : ℝ) + (b : ℝ) * t) ^ p₂ := by
      rw [tetration_three, ← hα_eq]
      simpa [hα_eq] using rpow_mul_linear_pow ht_pos hqa hqb
    rw [zpow_eq_div_pos_neg ht_ne p₁, zpow_eq_div_pos_neg hα_pos.ne' p₂] at hpow
    have hd1 : t ^ (intNegPart p₁) ≠ 0 := pow_ne_zero _ ht_ne
    have hd2 : ((a : ℝ) + (b : ℝ) * t) ^ (intNegPart p₂) ≠ 0 := pow_ne_zero _ hα_pos.ne'
    have hmul := congrArg (fun u => u * (t ^ (intNegPart p₁) * ((a : ℝ) + (b : ℝ) * t) ^ (intNegPart p₂))) hpow
    field_simp [hd1, hd2] at hmul
    linarith
  -- Split on whether `tetration t 3 ∈ span_ℚ(1, t)`.
  by_cases hspan3 : ∃ c d : ℚ, PiTower.FrozenRound4.tetration t 3 = (c : ℝ) + (d : ℝ) * t
  · -- Subcase C2: `tetration t 3 = c + d * t` gives a nonzero rational polynomial vanishing at `t`.
    rcases hspan3 with ⟨c, d, ht3_eq⟩
    let P : Polynomial ℚ :=
      (Polynomial.C c + Polynomial.C d * Polynomial.X) ^ q *
        Polynomial.X ^ (intNegPart p₁) *
        (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (intNegPart p₂) -
      Polynomial.X ^ (intPosPart p₁) *
        (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (intPosPart p₂)
    have hP_eval : Polynomial.aeval t P = 0 := by
      dsimp only [P]
      simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
        eq_ratCast]
      rw [← ht3_eq]
      linarith
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hEq :
          (Polynomial.C c + Polynomial.C d * Polynomial.X) ^ q *
            Polynomial.X ^ (intNegPart p₁) *
            (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (intNegPart p₂) =
          Polynomial.X ^ (intPosPart p₁) *
            (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (intPosPart p₂) :=
        sub_eq_zero.mp hP0
      have hdeg_cd :
          ((Polynomial.C c + Polynomial.C d * Polynomial.X) ^ q).natDegree ≤ q := by
        have h1 : (Polynomial.C c + Polynomial.C d * Polynomial.X).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
          refine le_trans (Polynomial.natDegree_mul_le) ?_
          simp
        exact le_trans (Polynomial.natDegree_pow_le) (by simpa using Nat.mul_le_mul_left q h1)
      by_cases ha0 : a = 0
      · -- Case `a = 0`: `b * t = t^t > t`, so `b > 1` and `p₂⁺ = q * b > q`, degree contradiction.
        have hb_gt1_R : (1 : ℝ) < (b : ℝ) := by
          have : (b : ℝ) * t > 1 * t := by
            rw [ha0, Rat.cast_zero, zero_add] at ht2_eq
            linarith
          exact lt_of_mul_lt_mul_right this ht_pos.le
        have hb_gt1 : (1 : ℚ) < b := by exact_mod_cast hb_gt1_R
        have hp1_zero : p₁ = 0 := by
          have : (p₁ : ℚ) = 0 := by rw [← hqa, ha0, mul_zero]
          exact_mod_cast this
        have hp2_gt_q : (q : ℤ) < p₂ := by
          have hq_rat : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
          have : (q : ℚ) < (p₂ : ℚ) := by
            rw [← hqb]
            nlinarith
          exact_mod_cast this
        have hp1_pos0 : intPosPart p₁ = 0 := by simp [intPosPart, hp1_zero]
        have hp1_neg0 : intNegPart p₁ = 0 := by simp [intNegPart, hp1_zero]
        have hp2_neg0 : intNegPart p₂ = 0 := by unfold intNegPart; omega
        have hp2_pos_gt : q < intPosPart p₂ := by unfold intPosPart; omega
        rw [ha0, hp1_pos0, hp1_neg0, hp2_neg0] at hEq
        simp only [map_zero, zero_add, pow_zero, mul_one, one_mul] at hEq
        have hrhs_deg : ((Polynomial.C b * Polynomial.X) ^ intPosPart p₂).natDegree =
            intPosPart p₂ := by
          rw [mul_pow, ← Polynomial.C_pow,
            Polynomial.natDegree_C_mul (pow_ne_zero _ (by linarith : b ≠ 0)),
            Polynomial.natDegree_X_pow]
        have hdeg_eq := congrArg Polynomial.natDegree hEq
        rw [hrhs_deg] at hdeg_eq
        omega
      · by_cases hb0 : b = 0
        · -- Case `b = 0`: `a = t^t > t > 1`, so `p₁⁺ = q * a > q`, degree contradiction.
          have ha_gt1_R : (1 : ℝ) < (a : ℝ) := by
            rw [hb0, Rat.cast_zero, zero_mul, add_zero] at ht2_eq
            linarith
          have ha_gt1 : (1 : ℚ) < a := by exact_mod_cast ha_gt1_R
          have hp2_zero : p₂ = 0 := by
            have : (p₂ : ℚ) = 0 := by rw [← hqb, hb0, mul_zero]
            exact_mod_cast this
          have hp1_gt_q : (q : ℤ) < p₁ := by
            have hq_rat : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
            have : (q : ℚ) < (p₁ : ℚ) := by
              rw [← hqa]
              nlinarith
            exact_mod_cast this
          have hp2_pos0 : intPosPart p₂ = 0 := by simp [intPosPart, hp2_zero]
          have hp2_neg0 : intNegPart p₂ = 0 := by simp [intNegPart, hp2_zero]
          have hp1_neg0 : intNegPart p₁ = 0 := by unfold intNegPart; omega
          have hp1_pos_gt : q < intPosPart p₁ := by unfold intPosPart; omega
          rw [hb0, hp2_pos0, hp2_neg0, hp1_neg0] at hEq
          simp only [map_zero, zero_mul, add_zero, pow_zero, mul_one] at hEq
          have hdeg_eq := congrArg Polynomial.natDegree hEq
          rw [Polynomial.natDegree_X_pow] at hdeg_eq
          omega
        · -- Case `a ≠ 0 ∧ b ≠ 0`: evaluate at `0` and `-a / b`.
          have hp1_ne : p₁ ≠ 0 := by
            intro h0
            have : (q : ℚ) * a = 0 := by rw [hqa, h0]; simp
            exact ha0 ((mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hq_pos.ne'))
          have hp2_ne : p₂ ≠ 0 := by
            intro h0
            have : (q : ℚ) * b = 0 := by rw [hqb, h0]; simp
            exact hb0 ((mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hq_pos.ne'))
          rcases lt_or_gt_of_ne hp1_ne with hp1_lt | hp1_gt
          · -- Subcase `p₁ < 0`: eval at `0` gives `0 = a ^ p₂⁺ ≠ 0`.
            have hpos1 : intPosPart p₁ = 0 := by unfold intPosPart; omega
            have hneg1 : 0 < intNegPart p₁ := by unfold intNegPart; omega
            have hev := congrArg (Polynomial.eval (0 : ℚ)) hEq
            simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X, hpos1, pow_zero, one_mul,
              zero_pow hneg1.ne', mul_zero, zero_mul, add_zero] at hev
            exact pow_ne_zero _ ha0 hev.symm
          · -- Subcase `p₁ > 0`: eval at `0` forces `c = 0`, then eval at `-a / b` forces contradiction.
            have hpos1 : 0 < intPosPart p₁ := by unfold intPosPart; omega
            have hneg1 : intNegPart p₁ = 0 := by unfold intNegPart; omega
            have hev0 := congrArg (Polynomial.eval (0 : ℚ)) hEq
            simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X, hneg1, pow_zero, mul_one,
              zero_pow hpos1.ne', mul_zero, zero_mul, add_zero] at hev0
            have hc0 : c = 0 := by
              have hc_pow : c ^ q = 0 :=
                (mul_eq_zero.mp hev0).resolve_right (pow_ne_zero _ ha0)
              exact eq_zero_of_pow_eq_zero hc_pow
            let r0 : ℚ := -(a / b)
            have hr0_ne : r0 ≠ 0 := neg_ne_zero.mpr (div_ne_zero ha0 hb0)
            have hlin_r0 : a + b * r0 = 0 := by
              dsimp only [r0]
              field_simp [hb0]
              ring
            have hevr := congrArg (Polynomial.eval r0) hEq
            simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X, hc0, zero_add, hneg1, pow_zero, mul_one,
              hlin_r0] at hevr
            rcases lt_or_gt_of_ne hp2_ne with hp2_lt | hp2_gt
            · have hpos2 : intPosPart p₂ = 0 := by unfold intPosPart; omega
              have hneg2 : 0 < intNegPart p₂ := by unfold intNegPart; omega
              rw [hpos2, pow_zero, mul_one, zero_pow hneg2.ne', mul_zero] at hevr
              exact pow_ne_zero _ hr0_ne hevr.symm
            · have hpos2 : 0 < intPosPart p₂ := by unfold intPosPart; omega
              have hneg2 : intNegPart p₂ = 0 := by unfold intNegPart; omega
              rw [hneg2, pow_zero, mul_one, zero_pow hpos2.ne', mul_zero] at hevr
              have hdr0 : d * r0 = 0 := eq_zero_of_pow_eq_zero hevr
              have hd0 : d = 0 := (mul_eq_zero.mp hdr0).resolve_right hr0_ne
              rw [hc0, hd0] at ht3_eq
              simp only [Rat.cast_zero, zero_mul, add_zero] at ht3_eq
              linarith
    exact ht_trans ⟨P, hP_ne, hP_eval⟩
  · -- Subcase C1: `tetration t 3 ∉ span_ℚ(1, t)`, so `![y 0, y 1, y 3]` is `ℚ`-independent,
    -- while `tetration t 3` is algebraic over `ℚ(t)` ⇒ `SchanuelAt ![y 0, y 1, y 3]` gives `3 ≤ 2`.
    have ht_not_rat : ¬ ∃ r : ℚ, (r : ℝ) = t := by
      rintro ⟨r, rfl⟩
      exact ht_trans (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)
    have hlin13 : LinearIndependent ℚ (![(1 : ℝ), t, PiTower.FrozenRound4.tetration t 3]) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : (g 0 : ℝ) + (g 1 : ℝ) * t +
          (g 2 : ℝ) * PiTower.FrozenRound4.tetration t 3 = 0 := by
        simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
      have hg2 : g 2 = 0 := by
        by_contra hne
        apply hspan3
        refine ⟨-(g 0 / g 2), -(g 1 / g 2), ?_⟩
        have hneR : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
        push_cast
        field_simp [hneR]
        linarith
      rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hsum
      have hg1 : g 1 = 0 := by
        by_contra hne
        apply ht_not_rat
        refine ⟨-(g 0 / g 1), ?_⟩
        have hneR : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
        push_cast
        field_simp [hneR]
        linarith
      have hg0 : g 0 = 0 := by
        rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
        exact Rat.cast_eq_zero.mp hsum
      intro i; fin_cases i
      · exact hg0
      · exact hg1
      · exact hg2
    have hlogt_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hlin_y013 : LinearIndependent ℚ
        ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 3 * Real.log t] := by
      have h := linearIndependent_mul_right_of_ne_zero hlogt_ne hlin13
      convert h using 1
      ext i; fin_cases i <;> simp
    -- `tetration t 3` is algebraic over `K := ℚ(t)`.
    let K := IntermediateField.adjoin ℚ ({t} : Set ℝ)
    let tK : K := ⟨t, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton t)⟩
    let αK : K := ⟨(a : ℝ) + (b : ℝ) * t,
      K.add_mem (K.algebraMap_mem a) (K.mul_mem (K.algebraMap_mem b) tK.2)⟩
    let Rpoly : Polynomial K :=
      Polynomial.C (tK ^ (intNegPart p₁) * αK ^ (intNegPart p₂)) * Polynomial.X ^ q -
        Polynomial.C (tK ^ (intPosPart p₁) * αK ^ (intPosPart p₂))
    have htK_ne : tK ≠ 0 := fun h => ht_ne (congrArg Subtype.val h)
    have hαK_ne : αK ≠ 0 := fun h => hα_pos.ne' (congrArg Subtype.val h)
    have hR_ne : Rpoly ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial K => p.coeff q) h0
      dsimp only [Rpoly] at hc
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
        Polynomial.coeff_zero, ↓reduceIte, hq_pos.ne', sub_zero] at hc
      exact mul_ne_zero (pow_ne_zero _ htK_ne) (pow_ne_zero _ hαK_ne) hc
    have hR_eval : Polynomial.aeval (PiTower.FrozenRound4.tetration t 3) Rpoly = 0 := by
      dsimp only [Rpoly]
      simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      change t ^ (intNegPart p₁) * ((a : ℝ) + (b : ℝ) * t) ^ (intNegPart p₂) *
          (PiTower.FrozenRound4.tetration t 3) ^ q -
        t ^ (intPosPart p₁) * ((a : ℝ) + (b : ℝ) * t) ^ (intPosPart p₂) = 0
      linarith
    have ht3_alg_K : IsAlgebraic K (PiTower.FrozenRound4.tetration t 3) := ⟨Rpoly, hR_ne, hR_eval⟩
    have ht3_alg_lt : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![Real.log t, t]))
        (PiTower.FrozenRound4.tetration t 3) := by
      refine isAlgebraic_adjoin_mono ?_ ht3_alg_K
      intro u hu
      rw [Set.mem_singleton_iff] at hu
      exact ⟨1, hu.symm⟩
    let s := Set.range ![Real.log t, t]
    let L := IntermediateField.adjoin ℚ (insert (PiTower.FrozenRound4.tetration t 3) s)
    have ht3_mem : PiTower.FrozenRound4.tetration t 3 ∈ L :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hlog_mem : Real.log t ∈ L :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    have ht_mem : t ∈ L :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
    have ht2_mem : PiTower.FrozenRound4.tetration t 2 ∈ L := by
      rw [ht2_eq]
      exact L.add_mem (L.algebraMap_mem a) (L.mul_mem (L.algebraMap_mem b) ht_mem)
    have hexp0 : Real.exp (Real.log t) = t := Real.exp_log ht_pos
    have hexp1 : Real.exp (t * Real.log t) = PiTower.FrozenRound4.tetration t 2 := by
      simpa [tetration_one] using exp_tetration_mul_log ht_pos 1
    have hexp3 : Real.exp (PiTower.FrozenRound4.tetration t 3 * Real.log t) = (N : ℝ) := by
      rw [← htet4]
      exact exp_tetration_mul_log ht_pos 3
    have hsub : IntermediateField.adjoin ℚ
        (Set.range ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 3 * Real.log t] ∪
          Set.range fun i => Real.exp
            (![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 3 * Real.log t] i)) ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact hlog_mem
        · exact L.mul_mem ht_mem hlog_mem
        · exact L.mul_mem ht3_mem hlog_mem
      · fin_cases i
        · simpa [hexp0] using ht_mem
        · simpa [hexp1] using ht2_mem
        · simp [hexp3]
    have htr_le2 : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 3 * Real.log t] ∪
            Set.range fun i => Real.exp
              (![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 3 * Real.log t] i))) ≤
        ((2 : ℕ) : Cardinal) := by
      have hm := trdeg_le_of_injective (IntermediateField.inclusion hsub)
        (IntermediateField.inclusion_injective hsub)
      exact hm.trans
        ((trdeg_adjoin_insert_le_of_isAlgebraic_adjoin ht3_alg_lt).trans
          (PiTower.RationalTowers.trdeg_adjoin_range_real_le ![Real.log t, t]))
    have h32 : ((3 : ℕ) : Cardinal) ≤ ((2 : ℕ) : Cardinal) := (hS013 hlin_y013).trans htr_le2
    have h32_nat : (3 : ℕ) ≤ 2 := by exact_mod_cast h32
    omega

/-- Step D helper: for transcendental `t > 1` with `LinearIndependent ℚ ![1, t, tetration t 2]`
and `tetration t 4 = N` (`N ≥ 2`), `SchanuelAt ![y 0, y 1, y 2]` excludes
`tetration t 3 ∈ span_ℚ(1, t, tetration t 2)`. -/
private theorem not_tet3_mem_span_one_t_tet2 {t : ℝ} {N : ℤ} (ht1 : 1 < t)
    (ht_trans : Transcendental ℚ t)
    (hlin2 : LinearIndependent ℚ (![(1 : ℝ), t, PiTower.FrozenRound4.tetration t 2]))
    (hN2 : 2 ≤ N) (htet4 : PiTower.FrozenRound4.tetration t 4 = (N : ℝ))
    (hS3 : PiTower.FrozenRound3.SchanuelAt
      ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t]) :
    ¬ ∃ a b c : ℚ, PiTower.FrozenRound4.tetration t 3 =
      (a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.FrozenRound4.tetration t 2 := by
  rintro ⟨a, b, c, ht3_eq⟩
  have ht_pos : 0 < t := lt_trans zero_lt_one ht1
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have ht2_pos : 0 < PiTower.FrozenRound4.tetration t 2 :=
    lt_trans zero_lt_one (one_lt_tetration_of_one_lt ht1 2 (by decide))
  have ht3_pos : 0 < PiTower.FrozenRound4.tetration t 3 :=
    lt_trans zero_lt_one (one_lt_tetration_of_one_lt ht1 3 (by decide))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  let q : ℕ := a.den * b.den * c.den
  let p₁ : ℤ := a.num * ((b.den * c.den : ℕ) : ℤ)
  let p₂ : ℤ := b.num * ((a.den * c.den : ℕ) : ℤ)
  let p₃ : ℤ := c.num * ((a.den * b.den : ℕ) : ℤ)
  have hq_pos : 0 < q := Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos
  have hqa : (q : ℚ) * a = (p₁ : ℚ) := by
    dsimp only [q, p₁]
    push_cast
    calc (a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ) * a
        = ((a.den : ℚ) * a) * ((b.den : ℚ) * (c.den : ℚ)) := by ring
      _ = (a.num : ℚ) * ((b.den : ℚ) * (c.den : ℚ)) := by rw [rat_mul_den a]
  have hqb : (q : ℚ) * b = (p₂ : ℚ) := by
    dsimp only [q, p₂]
    push_cast
    calc (a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ) * b
        = ((b.den : ℚ) * b) * ((a.den : ℚ) * (c.den : ℚ)) := by ring
      _ = (b.num : ℚ) * ((a.den : ℚ) * (c.den : ℚ)) := by rw [rat_mul_den b]
  have hqc : (q : ℚ) * c = (p₃ : ℚ) := by
    dsimp only [q, p₃]
    push_cast
    calc (a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ) * c
        = ((c.den : ℚ) * c) * ((a.den : ℚ) * (b.den : ℚ)) := by ring
      _ = (c.num : ℚ) * ((a.den : ℚ) * (b.den : ℚ)) := by rw [rat_mul_den c]
  -- Exact algebraic identity from `N = tetration t 4 = t ^ (a + b t + c t^t)`.
  have hidN : (N : ℝ) ^ q * t ^ (intNegPart p₁) *
      (PiTower.FrozenRound4.tetration t 2) ^ (intNegPart p₂) *
      ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.FrozenRound4.tetration t 2) ^ (intNegPart p₃) =
      t ^ (intPosPart p₁) *
      (PiTower.FrozenRound4.tetration t 2) ^ (intPosPart p₂) *
      ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.FrozenRound4.tetration t 2) ^ (intPosPart p₃) := by
    have hpow : (N : ℝ) ^ q =
        t ^ p₁ * (PiTower.FrozenRound4.tetration t 2) ^ p₂ *
          ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.FrozenRound4.tetration t 2) ^ p₃ := by
      have h1 : (N : ℝ) ^ q = (t ^ ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * (t ^ t))) ^ q := by
        rw [← htet4, tetration_four, ← tetration_three, ht3_eq, tetration_two]
      rw [h1, rpow_mul_affine_three_pow ht_pos hqa hqb hqc, ← tetration_three, ← tetration_two, ht3_eq]
    rw [zpow_eq_div_pos_neg ht_ne p₁, zpow_eq_div_pos_neg ht2_pos.ne' p₂,
      zpow_eq_div_pos_neg (by rw [← ht3_eq]; exact ht3_pos.ne') p₃] at hpow
    have hd1 : t ^ (intNegPart p₁) ≠ 0 := pow_ne_zero _ ht_ne
    have hd2 : (PiTower.FrozenRound4.tetration t 2) ^ (intNegPart p₂) ≠ 0 := pow_ne_zero _ ht2_pos.ne'
    have hd3 : ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.FrozenRound4.tetration t 2) ^ (intNegPart p₃) ≠ 0 :=
      pow_ne_zero _ (by rw [← ht3_eq]; exact ht3_pos.ne')
    have hmul := congrArg (fun u => u *
      (t ^ (intNegPart p₁) * (PiTower.FrozenRound4.tetration t 2) ^ (intNegPart p₂) *
        ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.FrozenRound4.tetration t 2) ^ (intNegPart p₃))) hpow
    field_simp [hd1, hd2, hd3] at hmul
    linarith
  -- Construct a nonzero polynomial `Q ∈ (ℚ(t))[Y]` vanishing at `Y = tetration t 2`.
  let K := IntermediateField.adjoin ℚ ({t} : Set ℝ)
  let tK : K := ⟨t, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton t)⟩
  let αK : K := ⟨(a : ℝ) + (b : ℝ) * t,
    K.add_mem (K.algebraMap_mem a) (K.mul_mem (K.algebraMap_mem b) tK.2)⟩
  let NK : K := algebraMap ℚ K (N : ℚ)
  let cK : K := algebraMap ℚ K c
  have htK_ne : tK ≠ 0 := fun h => ht_ne (congrArg Subtype.val h)
  have hNK_ne : NK ≠ 0 := fun h => hN_pos.ne' (by simpa [NK] using congrArg Subtype.val h)
  let Q : Polynomial K :=
    Polynomial.C (NK ^ q * tK ^ (intNegPart p₁)) *
      Polynomial.X ^ (intNegPart p₂) *
      (Polynomial.C αK + Polynomial.C cK * Polynomial.X) ^ (intNegPart p₃) -
    Polynomial.C (tK ^ (intPosPart p₁)) *
      Polynomial.X ^ (intPosPart p₂) *
      (Polynomial.C αK + Polynomial.C cK * Polynomial.X) ^ (intPosPart p₃)
  have hQ_eval : Polynomial.aeval (PiTower.FrozenRound4.tetration t 2) Q = 0 := by
    dsimp only [Q]
    simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X]
    change (N : ℝ) ^ q * t ^ (intNegPart p₁) *
        (PiTower.FrozenRound4.tetration t 2) ^ (intNegPart p₂) *
        ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.FrozenRound4.tetration t 2) ^ (intNegPart p₃) -
      t ^ (intPosPart p₁) *
        (PiTower.FrozenRound4.tetration t 2) ^ (intPosPart p₂) *
        ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.FrozenRound4.tetration t 2) ^ (intPosPart p₃) = 0
    linarith
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hEq :
        Polynomial.C (NK ^ q * tK ^ (intNegPart p₁)) *
          Polynomial.X ^ (intNegPart p₂) *
          (Polynomial.C αK + Polynomial.C cK * Polynomial.X) ^ (intNegPart p₃) =
        Polynomial.C (tK ^ (intPosPart p₁)) *
          Polynomial.X ^ (intPosPart p₂) *
          (Polynomial.C αK + Polynomial.C cK * Polynomial.X) ^ (intPosPart p₃) :=
      sub_eq_zero.mp hQ0
    by_cases hc0 : c = 0
    · -- Case `c = 0`: `p₃ = 0` and `(a, b) ≠ (0, 0)`.
      have hp3_zero : p₃ = 0 := by
        have : (p₃ : ℚ) = 0 := by rw [← hqc, hc0, mul_zero]
        exact_mod_cast this
      have hp3_pos0 : intPosPart p₃ = 0 := by simp [intPosPart, hp3_zero]
      have hp3_neg0 : intNegPart p₃ = 0 := by simp [intNegPart, hp3_zero]
      rw [hp3_pos0, hp3_neg0] at hEq
      simp only [pow_zero, mul_one] at hEq
      by_cases hp2_zero : p₂ = 0
      · -- Subcase `p₂ = 0`: then `b = 0`, so `a ≠ 0` and `p₁ ≠ 0`, yielding algebraic relation for `t`.
        have hb0 : b = 0 := by
          have : (q : ℚ) * b = 0 := by rw [hqb, hp2_zero]; simp
          exact (mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hq_pos.ne')
        have ha0 : a ≠ 0 := by
          intro h0
          rw [h0, hb0, hc0] at ht3_eq
          simp only [Rat.cast_zero, zero_mul, add_zero] at ht3_eq
          linarith
        have hp1_ne : p₁ ≠ 0 := by
          intro h0
          have : (q : ℚ) * a = 0 := by rw [hqa, h0]; simp
          exact ha0 ((mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hq_pos.ne'))
        have hev0 := congrArg (Polynomial.eval (0 : K)) hEq
        have hp2_pos0 : intPosPart p₂ = 0 := by simp [intPosPart, hp2_zero]
        have hp2_neg0 : intNegPart p₂ = 0 := by simp [intNegPart, hp2_zero]
        rw [hp2_pos0, hp2_neg0] at hev0
        simp only [Polynomial.eval_C, pow_zero, mul_one] at hev0
        have hev_R : (N : ℝ) ^ q * t ^ (intNegPart p₁) = t ^ (intPosPart p₁) := by
          simpa [NK, tK] using congrArg Subtype.val hev0
        let Pt : Polynomial ℚ :=
          Polynomial.C ((N : ℚ) ^ q) * Polynomial.X ^ (intNegPart p₁) -
            Polynomial.X ^ (intPosPart p₁)
        have hPt_eval : Polynomial.aeval t Pt = 0 := by
          dsimp only [Pt]
          simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            eq_ratCast, Rat.cast_intCast]
          linarith
        have hPt_ne : Pt ≠ 0 := by
          intro h0
          have hEq_t : Polynomial.C ((N : ℚ) ^ q) * Polynomial.X ^ (intNegPart p₁) =
              Polynomial.X ^ (intPosPart p₁) := sub_eq_zero.mp h0
          have hev_t0 := congrArg (Polynomial.eval (0 : ℚ)) hEq_t
          rcases lt_or_gt_of_ne hp1_ne with hp1_lt | hp1_gt
          · have hpos1 : intPosPart p₁ = 0 := by unfold intPosPart; omega
            have hneg1 : 0 < intNegPart p₁ := by unfold intNegPart; omega
            simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_one, hpos1, pow_zero, zero_pow hneg1.ne',
              mul_zero] at hev_t0
            exact zero_ne_one hev_t0
          · have hpos1 : 0 < intPosPart p₁ := by unfold intPosPart; omega
            have hneg1 : intNegPart p₁ = 0 := by unfold intNegPart; omega
            simp only [Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hneg1,
              pow_zero, mul_one, zero_pow hpos1.ne'] at hev_t0
            have hNq_ne : (N : ℚ) ^ q ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show N ≠ 0 by omega))
            exact hNq_ne hev_t0
        exact ht_trans ⟨Pt, hPt_ne, hPt_eval⟩
      · -- Subcase `p₂ ≠ 0`: eval at `0` gives one side `0` and the other nonzero.
        have hev0 := congrArg (Polynomial.eval (0 : K)) hEq
        rcases lt_or_gt_of_ne hp2_zero with hp2_lt | hp2_gt
        · have hpos2 : intPosPart p₂ = 0 := by unfold intPosPart; omega
          have hneg2 : 0 < intNegPart p₂ := by unfold intNegPart; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
            Polynomial.eval_X, hpos2, pow_zero, mul_one, zero_pow hneg2.ne', mul_zero] at hev0
          exact pow_ne_zero _ htK_ne hev0.symm
        · have hpos2 : 0 < intPosPart p₂ := by unfold intPosPart; omega
          have hneg2 : intNegPart p₂ = 0 := by unfold intNegPart; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
            Polynomial.eval_X, hneg2, pow_zero, mul_one, zero_pow hpos2.ne', mul_zero] at hev0
          exact mul_ne_zero (pow_ne_zero _ hNK_ne) (pow_ne_zero _ htK_ne) hev0
    · -- Case `c ≠ 0`: `p₃ ≠ 0`.
      have hcK_ne : cK ≠ 0 := by
        intro h0
        exact hc0 (by simpa [cK] using congrArg Subtype.val h0)
      have hp3_ne : p₃ ≠ 0 := by
        intro h0
        have : (q : ℚ) * c = 0 := by rw [hqc, h0]; simp
        exact hc0 ((mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hq_pos.ne'))
      by_cases hα0 : αK = 0
      · -- Subcase `αK = 0`: `a + b * t = 0`, so `a = 0, b = 0` (since `t` is transcendental),
        -- hence `p₁ = p₂ = 0`, and eval at `0` contradicts `p₃ ≠ 0`.
        have hab_R : (a : ℝ) + (b : ℝ) * t = 0 := by simpa [αK] using congrArg Subtype.val hα0
        have hb0 : b = 0 := by
          by_contra hne
          apply ht_trans
          have ht_eq_rat : t = ((-(a / b) : ℚ) : ℝ) := by
            have hneR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
            push_cast; field_simp [hneR]; linarith
          rw [ht_eq_rat]
          simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (-(a / b))
        have ha0 : a = 0 := by
          rw [hb0, Rat.cast_zero, zero_mul, add_zero] at hab_R
          exact Rat.cast_eq_zero.mp hab_R
        have hp1_zero : p₁ = 0 := by
          have : (p₁ : ℚ) = 0 := by rw [← hqa, ha0, mul_zero]
          exact_mod_cast this
        have hp2_zero : p₂ = 0 := by
          have : (p₂ : ℚ) = 0 := by rw [← hqb, hb0, mul_zero]
          exact_mod_cast this
        have hev0 := congrArg (Polynomial.eval (0 : K)) hEq
        have hpos1 : intPosPart p₁ = 0 := by simp [intPosPart, hp1_zero]
        have hneg1 : intNegPart p₁ = 0 := by simp [intNegPart, hp1_zero]
        have hpos2 : intPosPart p₂ = 0 := by simp [intPosPart, hp2_zero]
        have hneg2 : intNegPart p₂ = 0 := by simp [intNegPart, hp2_zero]
        rw [hα0, hpos1, hneg1, hpos2, hneg2] at hev0
        rcases lt_or_gt_of_ne hp3_ne with hp3_lt | hp3_gt
        · have hpos3 : intPosPart p₃ = 0 := by unfold intPosPart; omega
          have hneg3 : 0 < intNegPart p₃ := by unfold intNegPart; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X, hpos3, pow_zero, mul_one, zero_add,
            mul_zero, zero_pow hneg3.ne'] at hev0
          exact zero_ne_one hev0
        · have hpos3 : 0 < intPosPart p₃ := by unfold intPosPart; omega
          have hneg3 : intNegPart p₃ = 0 := by unfold intNegPart; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X, hneg3, pow_zero, mul_one, zero_add,
            mul_zero, zero_pow hpos3.ne'] at hev0
          exact pow_ne_zero _ hNK_ne hev0
      · -- Subcase `αK ≠ 0 ∧ cK ≠ 0`: evaluate `hEq` at `r0 = -(αK / cK) ≠ 0`.
        let r0 : K := -(αK / cK)
        have hr0_ne : r0 ≠ 0 := neg_ne_zero.mpr (div_ne_zero hα0 hcK_ne)
        have hlin_r0 : αK + cK * r0 = 0 := by
          dsimp only [r0]
          field_simp [hcK_ne]
          ring
        have hevr := congrArg (Polynomial.eval r0) hEq
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, hlin_r0] at hevr
        rcases lt_or_gt_of_ne hp3_ne with hp3_lt | hp3_gt
        · have hpos3 : intPosPart p₃ = 0 := by unfold intPosPart; omega
          have hneg3 : 0 < intNegPart p₃ := by unfold intNegPart; omega
          rw [hpos3, pow_zero, mul_one, zero_pow hneg3.ne', mul_zero] at hevr
          exact mul_ne_zero (pow_ne_zero _ htK_ne) (pow_ne_zero _ hr0_ne) hevr.symm
        · have hpos3 : 0 < intPosPart p₃ := by unfold intPosPart; omega
          have hneg3 : intNegPart p₃ = 0 := by unfold intNegPart; omega
          rw [hneg3, pow_zero, mul_one, zero_pow hpos3.ne', mul_zero] at hevr
          exact mul_ne_zero
            (mul_ne_zero (pow_ne_zero _ hNK_ne) (pow_ne_zero _ htK_ne))
            (pow_ne_zero _ hr0_ne) hevr
  -- Therefore `tetration t 2` is algebraic over `ℚ(log t, t)`, contradicting `SchanuelAt y₃`.
  have ht2_alg_K : IsAlgebraic K (PiTower.FrozenRound4.tetration t 2) := ⟨Q, hQ_ne, hQ_eval⟩
  have ht2_alg_lt : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![Real.log t, t]))
      (PiTower.FrozenRound4.tetration t 2) := by
    refine isAlgebraic_adjoin_mono ?_ ht2_alg_K
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    exact ⟨1, hu.symm⟩
  have hlogt_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hlin_y3 : LinearIndependent ℚ
      ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t] := by
    have h := linearIndependent_mul_right_of_ne_zero hlogt_ne hlin2
    convert h using 1
    ext i; fin_cases i <;> simp
  let s := Set.range ![Real.log t, t]
  let L := IntermediateField.adjoin ℚ (insert (PiTower.FrozenRound4.tetration t 2) s)
  have ht2_mem : PiTower.FrozenRound4.tetration t 2 ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hlog_mem : Real.log t ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have ht_mem : t ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  have ht3_mem : PiTower.FrozenRound4.tetration t 3 ∈ L := by
    rw [ht3_eq]
    exact L.add_mem (L.add_mem (L.algebraMap_mem a) (L.mul_mem (L.algebraMap_mem b) ht_mem))
      (L.mul_mem (L.algebraMap_mem c) ht2_mem)
  have hexp0 : Real.exp (Real.log t) = t := Real.exp_log ht_pos
  have hexp1 : Real.exp (t * Real.log t) = PiTower.FrozenRound4.tetration t 2 := by
    simpa [tetration_one] using exp_tetration_mul_log ht_pos 1
  have hexp2 : Real.exp (PiTower.FrozenRound4.tetration t 2 * Real.log t) =
      PiTower.FrozenRound4.tetration t 3 := exp_tetration_mul_log ht_pos 2
  have hsub : IntermediateField.adjoin ℚ
      (Set.range ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t] ∪
        Set.range fun i => Real.exp
          (![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t] i)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hlog_mem
      · exact L.mul_mem ht_mem hlog_mem
      · exact L.mul_mem ht2_mem hlog_mem
    · fin_cases i
      · simpa [hexp0] using ht_mem
      · simpa [hexp1] using ht2_mem
      · simpa [hexp2] using ht3_mem
  have htr_le2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t] ∪
          Set.range fun i => Real.exp
            (![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t] i))) ≤
      ((2 : ℕ) : Cardinal) := by
    have hm := trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion_injective hsub)
    exact hm.trans
      ((trdeg_adjoin_insert_le_of_isAlgebraic_adjoin ht2_alg_lt).trans
        (PiTower.RationalTowers.trdeg_adjoin_range_real_le ![Real.log t, t]))
  have h32 : ((3 : ℕ) : Cardinal) ≤ ((2 : ℕ) : Cardinal) := (hS3 hlin_y3).trans htr_le2
  have h32_nat : (3 : ℕ) ≤ 2 := by exact_mod_cast h32
  omega

/-! ## Section 4: Main Schanuel-Conditional Real Super-Root Barrier Theorems -/

/-- Full Real Schanuel's Conjecture, stated purely as an explicit `Prop` hypothesis. -/
def RealSchanuel : Prop :=
  ∀ {n : ℕ} (x : Fin n → ℝ), PiTower.FrozenRound3.SchanuelAt x

/-- **Schanuel-Conditional Transcendence & Exact Zero-Predimension of Real Fourth Super-Roots:**
For any non-integer real `t > 1` with `tetration t 4 = N` (`N ≥ 2`), let
`y = ![Real.log t, t * Real.log t, tetration t 2 * Real.log t, tetration t 3 * Real.log t]`.
Assuming `PiTower.FrozenRound3.SchanuelAt` on the five sub-tuples `![y 0, y 1]`, `![y 0, y 1, y 2]`,
`y`, `![y 0, y 2, y 3]`, and `![y 0, y 1, y 3]`:
- (a) `LinearIndependent ℚ y`,
- (b) `Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range y ∪ Set.range (Real.exp ∘ y))) = 4`
      (exact Zilber predimension `δ = 4 - 4 = 0`),
- (c) `AlgebraicIndependent ℚ ![Real.log t, t, tetration t 2, tetration t 3]`, and in particular
      `Transcendental ℚ t`. -/
theorem superroot_schanuel_transcendental {t : ℝ} {N : ℤ} (ht1 : 1 < t)
    (ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ)) (hN2 : 2 ≤ N)
    (htet4 : PiTower.FrozenRound4.tetration t 4 = (N : ℝ))
    (hS2 : PiTower.FrozenRound3.SchanuelAt ![Real.log t, t * Real.log t])
    (hS3 : PiTower.FrozenRound3.SchanuelAt
      ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t])
    (hS4 : PiTower.FrozenRound3.SchanuelAt
      ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
        PiTower.FrozenRound4.tetration t 3 * Real.log t])
    (hS023 : PiTower.FrozenRound3.SchanuelAt
      ![Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
        PiTower.FrozenRound4.tetration t 3 * Real.log t])
    (hS013 : PiTower.FrozenRound3.SchanuelAt
      ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 3 * Real.log t]) :
    let y : Fin 4 → ℝ :=
      ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
        PiTower.FrozenRound4.tetration t 3 * Real.log t]
    LinearIndependent ℚ y ∧
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range y ∪ Set.range (Real.exp ∘ y))) = ((4 : ℕ) : Cardinal) ∧
    AlgebraicIndependent ℚ
      ![Real.log t, t, PiTower.FrozenRound4.tetration t 2, PiTower.FrozenRound4.tetration t 3] ∧
    Transcendental ℚ t := by
  dsimp only
  have ht_pos : 0 < t := lt_trans zero_lt_one ht1
  have hlogt_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  -- Step A: `t ∉ ℚ`
  have ht_not_rat : ¬ ∃ r : ℚ, (r : ℝ) = t :=
    not_rat_of_superroot ht1 ht_nonint hN2 htet4 hS023
  -- Step B: `Transcendental ℚ t`
  have ht_trans : Transcendental ℚ t :=
    transcendental_of_superroot_not_rat ht1 ht_not_rat htet4 hS2 hS3 hS4
  -- Step C: `LinearIndependent ℚ ![1, t, tetration t 2]`
  have hnot_span2 := not_tet2_mem_span_one_t ht1 ht_trans htet4 hS013
  have hlin2 : LinearIndependent ℚ (![(1 : ℝ), t, PiTower.FrozenRound4.tetration t 2]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * t +
        (g 2 : ℝ) * PiTower.FrozenRound4.tetration t 2 = 0 := by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
    have hg2 : g 2 = 0 := by
      by_contra hne
      apply hnot_span2
      refine ⟨-(g 0 / g 2), -(g 1 / g 2), ?_⟩
      have hneR : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast; field_simp [hneR]; linarith
    rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hsum
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply ht_not_rat
      refine ⟨-(g 0 / g 1), ?_⟩
      have hneR : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast; field_simp [hneR]; linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact Rat.cast_eq_zero.mp hsum
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  -- Step D: `LinearIndependent ℚ ![1, t, tetration t 2, tetration t 3]`
  have hnot_span3 := not_tet3_mem_span_one_t_tet2 ht1 ht_trans hlin2 hN2 htet4 hS3
  have hlin3 : LinearIndependent ℚ
      (![(1 : ℝ), t, PiTower.FrozenRound4.tetration t 2, PiTower.FrozenRound4.tetration t 3]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * t + (g 2 : ℝ) * PiTower.FrozenRound4.tetration t 2 +
        (g 3 : ℝ) * PiTower.FrozenRound4.tetration t 3 = 0 := by
      simpa [Fin.sum_univ_four, Rat.smul_def, add_assoc] using hg
    have hg3 : g 3 = 0 := by
      by_contra hne
      apply hnot_span3
      refine ⟨-(g 0 / g 3), -(g 1 / g 3), -(g 2 / g 3), ?_⟩
      have hneR : (g 3 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast; field_simp [hneR]; linarith
    rw [hg3, Rat.cast_zero, zero_mul, add_zero] at hsum
    have h012 := (Fintype.linearIndependent_iff.mp hlin2) ![g 0, g 1, g 2] (by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hsum)
    intro i; fin_cases i
    · exact h012 0
    · exact h012 1
    · exact h012 2
    · exact hg3
  let y : Fin 4 → ℝ :=
    ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
      PiTower.FrozenRound4.tetration t 3 * Real.log t]
  have hlin_y : LinearIndependent ℚ y := by
    have h := linearIndependent_mul_right_of_ne_zero hlogt_ne hlin3
    convert h using 1
    ext i; fin_cases i <;> simp [y]
  -- Identify `ℚ(y, exp ∘ y) = ℚ(log t, t, tetration t 2, tetration t 3)`.
  let u : Fin 4 → ℝ :=
    ![Real.log t, t, PiTower.FrozenRound4.tetration t 2, PiTower.FrozenRound4.tetration t 3]
  let F := IntermediateField.adjoin ℚ (Set.range y ∪ Set.range (Real.exp ∘ y))
  let G := IntermediateField.adjoin ℚ (Set.range u)
  have hexp0 : Real.exp (Real.log t) = t := Real.exp_log ht_pos
  have hexp1 : Real.exp (t * Real.log t) = PiTower.FrozenRound4.tetration t 2 := by
    simpa [tetration_one] using exp_tetration_mul_log ht_pos 1
  have hexp2 : Real.exp (PiTower.FrozenRound4.tetration t 2 * Real.log t) =
      PiTower.FrozenRound4.tetration t 3 := exp_tetration_mul_log ht_pos 2
  have hexp3 : Real.exp (PiTower.FrozenRound4.tetration t 3 * Real.log t) = (N : ℝ) := by
    rw [← htet4]
    exact exp_tetration_mul_log ht_pos 3
  have hFG : F = G := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      have hu0 : Real.log t ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
      have hu1 : t ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
      have hu2 : PiTower.FrozenRound4.tetration t 2 ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
      have hu3 : PiTower.FrozenRound4.tetration t 3 ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩
      rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact hu0
        · exact G.mul_mem hu1 hu0
        · exact G.mul_mem hu2 hu0
        · exact G.mul_mem hu3 hu0
      · fin_cases i
        · simpa [y, Function.comp, hexp0] using hu1
        · simpa [y, Function.comp, hexp1] using hu2
        · simpa [y, Function.comp, hexp2] using hu3
        · simp [y, Function.comp, hexp3]
    · rw [IntermediateField.adjoin_le_iff]
      rintro z ⟨i, rfl⟩
      fin_cases i
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨0, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨0, by simpa [u, y, Function.comp] using hexp0⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨1, by simpa [u, y, Function.comp] using hexp1⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨2, by simpa [u, y, Function.comp] using hexp2⟩)
  have htr_ge4 : ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ F := hS4 hlin_y
  have htr_le4 : Algebra.trdeg ℚ F ≤ ((4 : ℕ) : Cardinal) := by
    rw [hFG]
    exact PiTower.RationalTowers.trdeg_adjoin_range_real_le u
  have htr_eq4 : Algebra.trdeg ℚ F = ((4 : ℕ) : Cardinal) := le_antisymm htr_le4 htr_ge4
  have halg_indep : AlgebraicIndependent ℚ u := by
    refine algIndep_of_card_le_trdeg_adjoin_real u ?_
    change ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ G
    rw [← hFG]
    exact htr_ge4
  exact ⟨hlin_y, htr_eq4, halg_indep, ht_trans⟩

/-- Convenience wrapper instantiating `superroot_schanuel_transcendental` from full `RealSchanuel`. -/
theorem superroot_real_schanuel_transcendental (hRS : RealSchanuel) {t : ℝ} {N : ℤ} (ht1 : 1 < t)
    (ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ)) (hN2 : 2 ≤ N)
    (htet4 : PiTower.FrozenRound4.tetration t 4 = (N : ℝ)) :
    let y : Fin 4 → ℝ :=
      ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
        PiTower.FrozenRound4.tetration t 3 * Real.log t]
    LinearIndependent ℚ y ∧
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range y ∪ Set.range (Real.exp ∘ y))) = ((4 : ℕ) : Cardinal) ∧
    AlgebraicIndependent ℚ
      ![Real.log t, t, PiTower.FrozenRound4.tetration t 2, PiTower.FrozenRound4.tetration t 3] ∧
    Transcendental ℚ t :=
  superroot_schanuel_transcendental ht1 ht_nonint hN2 htet4
    (hRS _) (hRS _) (hRS _) (hRS _) (hRS _)

/-- **Double-Lock Real Super-Root Schanuel Barrier in `(3, 4)`:**
Under `RealSchanuel`, every integer `N` strictly between `tetration 3 4` and `tetration 4 4`
determines a unique real fourth super-root `t ∈ (3, 4)` with `tetration t 4 = N`, and this `t` is
transcendental over `ℚ` with algebraically independent tower tuple
`![Real.log t, t, tetration t 2, tetration t 3]` and exact Zilber predimension `δ = 4 - 4 = 0`. -/
theorem existsUnique_transcendental_superroot_in_three_four (hRS : RealSchanuel) (N : ℤ)
    (h3 : PiTower.FrozenRound4.tetration 3 4 < (N : ℝ))
    (h4 : (N : ℝ) < PiTower.FrozenRound4.tetration 4 4) :
    ∃! t : ℝ, 3 < t ∧ t < 4 ∧ PiTower.FrozenRound4.tetration t 4 = (N : ℝ) ∧
      Transcendental ℚ t ∧
      AlgebraicIndependent ℚ
        ![Real.log t, t, PiTower.FrozenRound4.tetration t 2, PiTower.FrozenRound4.tetration t 3] ∧
      let y : Fin 4 → ℝ :=
        ![Real.log t, t * Real.log t, PiTower.FrozenRound4.tetration t 2 * Real.log t,
          PiTower.FrozenRound4.tetration t 3 * Real.log t]
      LinearIndependent ℚ y ∧
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range y ∪ Set.range (Real.exp ∘ y))) =
          ((4 : ℕ) : Cardinal) := by
  obtain ⟨t, ⟨ht3, ht4, htet4⟩, huniq⟩ := existsUnique_superroot_in_three_four N h3 h4
  have ht1 : 1 < t := by linarith
  have ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ) := by
    rintro ⟨m, rfl⟩
    have hm3 : (3 : ℤ) < m := by exact_mod_cast ht3
    have hm4 : m < 4 := by exact_mod_cast ht4
    omega
  have hN2 : 2 ≤ N := by
    have hN3 : (3 : ℝ) < (N : ℝ) := lt_trans three_lt_tetration_three_four h3
    have hN3Z : (3 : ℤ) < N := by exact_mod_cast hN3
    omega
  obtain ⟨hlin_y, htr_eq4, halg, htrans⟩ :=
    superroot_real_schanuel_transcendental hRS ht1 ht_nonint hN2 htet4
  refine ⟨t, ⟨ht3, ht4, htet4, htrans, halg, hlin_y, htr_eq4⟩, ?_⟩
  rintro s ⟨hs3, hs4, hstet4, _⟩
  exact huniq s ⟨hs3, hs4, hstet4⟩

end PiTower.RealSuperRootBarrier
