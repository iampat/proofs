import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Nat.Prime.Basic
import PiTower.Verified.Defs
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.FrozenRound3

/-!
# Track II Bronze & Reference: Level-4 Rational Power Towers
(`PiTower.Verified.RationalTowers`)

Proves the Round 3 Track II Bronze targets and Reference Schanuel reduction directly against
`PiTower.FrozenRound3`:
- `t2_1a_i : PiTower.FrozenRound3.T_T2_1a_i`: for `0 < r < 1`, `0 < tetration r 4 < 1` and `tetration r 4 ∉ ℤ`.
- `t2_1a_ii : PiTower.FrozenRound3.T_T2_1a_ii`: for `1 < r`, `1 < tetration r 4` and any integer value is `≥ 2`.
- `t2_1a_iii : PiTower.FrozenRound3.T_T2_1a_iii`: unconditional `ℚ`-linear independence of
  `![Real.log r, r ^ r * Real.log r, Real.log N]` for every non-integer rational `r > 1` and `N ≥ 2`.
- `t2_2 : PiTower.FrozenRound3.T_T2_2`: reference conditional reduction from the 3-tuple Schanuel
  instance at `(log r, r ^ r * log r, log N)` to `tetration r 4 ≠ N`.
-/

namespace PiTower.RationalTowers

open scoped Cardinal Polynomial
open PiTower.GelfondSchneiderCorollaries

/-! ## Track II Bronze: `T2.1a(i)`, `T2.1a(ii)`, `T2.1a(iii)` -/

/-- **T2.1a(i) (Bronze):** For every real `0 < r < 1`, `tetration r 4 ∈ (0, 1)`, hence is not an integer. -/
theorem t2_1a_i : PiTower.FrozenRound3.T_T2_1a_i := by
  unfold PiTower.FrozenRound3.T_T2_1a_i
  intro r hr0 hr1
  have hbounds : ∀ n : ℕ, 1 ≤ n →
      0 < PiTower.FrozenRound3.tetration r n ∧ PiTower.FrozenRound3.tetration r n < 1 := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact absurd hn (by decide)
    | succ m ih =>
      intro _
      cases m with
      | zero =>
        simp only [PiTower.FrozenRound3.tetration, Real.rpow_one]
        exact ⟨hr0, hr1⟩
      | succ k =>
        obtain ⟨hpos, _⟩ := ih (Nat.succ_pos k)
        simp only [PiTower.FrozenRound3.tetration]
        exact ⟨Real.rpow_pos_of_pos hr0 _, Real.rpow_lt_one hr0.le hr1 hpos⟩
  obtain ⟨hpos4, hlt4⟩ := hbounds 4 (by decide)
  refine ⟨hpos4, hlt4, ?_⟩
  rintro ⟨N, hN⟩
  rw [hN] at hpos4 hlt4
  have hN_gt0 : (0 : ℤ) < N := by exact_mod_cast hpos4
  have hN_lt1 : N < 1 := by exact_mod_cast hlt4
  omega

/-- **T2.1a(ii) (Bronze):** For every real `1 < r`, `1 < tetration r 4`, hence any integer value is `≥ 2`. -/
theorem t2_1a_ii : PiTower.FrozenRound3.T_T2_1a_ii := by
  unfold PiTower.FrozenRound3.T_T2_1a_ii
  intro r hr1
  have hgt1 : 1 < PiTower.FrozenRound3.tetration r 4 := by
    rw [frozen_tetration_eq]
    exact PiTower.one_lt_tetration hr1 (by decide)
  refine ⟨hgt1, ?_⟩
  intro N hN
  rw [hN] at hgt1
  have hN_gt1 : (1 : ℤ) < N := by exact_mod_cast hgt1
  omega

/-- **T2.1a(iii) (Bronze):** For every non-integer rational `r > 1` and every integer `N ≥ 2`,
the triple `![Real.log r, r ^ r * Real.log r, Real.log N]` is unconditionally `ℚ`-linearly independent. -/
theorem t2_1a_iii : PiTower.FrozenRound3.T_T2_1a_iii := by
  unfold PiTower.FrozenRound3.T_T2_1a_iii
  intro r hr1 hr_nonint N hN2
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr1
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := lt_trans zero_lt_one hr1_R
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos hr1_R
  have hN1_R : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
  have hN_pos_R : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN1_R
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1_R
  have hrr_irr : Irrational ((r : ℝ) ^ (r : ℝ)) := t1_1a r hr_pos hr_nonint
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℝ) * Real.log (r : ℝ) +
      (g 1 : ℝ) * ((r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ)) +
      (g 2 : ℝ) * Real.log (N : ℝ) = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  have hg2 : g 2 = 0 := by
    by_contra hg2_ne
    have hg2_ne_R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg2_ne
    by_cases hg1 : g 1 = 0
    · -- Subcase `g 1 = 0, g 2 ≠ 0`: reduces to `M ^ v * b ^ u = a ^ u`, contradicting `Coprime a b`.
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
      let q : ℚ := -(g 0 / g 2)
      have hlog_eq : Real.log (N : ℝ) = (q : ℝ) * Real.log (r : ℝ) := by
        have hq_cast : (q : ℝ) = -((g 0 : ℝ) / (g 2 : ℝ)) := by simp [q]
        rw [hq_cast]
        field_simp [hg2_ne_R]
        linarith
      have hq_pos_R : (0 : ℝ) < (q : ℝ) := by
        by_contra hle
        push Not at hle
        have : (q : ℝ) * Real.log (r : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle hlogr_pos.le
        linarith
      have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos_R
      have hnum_q_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
      have hnum_r_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr_pos
      let u : ℕ := q.num.toNat
      let v : ℕ := q.den
      let a : ℕ := r.num.toNat
      let b : ℕ := r.den
      let M : ℕ := N.toNat
      have hu_pos : 0 < u := by omega
      have hv_pos : 0 < v := q.pos
      have hb_pos : 0 < b := r.pos
      have hb_ge2 : 2 ≤ b := two_le_den_of_not_int hr_nonint
      have hM_cast : (M : ℝ) = (N : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (show (0 : ℤ) ≤ N by omega)
      have hq_cast : (q : ℝ) = (u : ℝ) / (v : ℝ) := by
        rw [Rat.cast_def]
        have : (q.num : ℝ) = (u : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg hnum_q_pos.le).symm
        rw [this]
      have hr_cast : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
        rw [Rat.cast_def]
        have : (r.num : ℝ) = (a : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg hnum_r_pos.le).symm
        rw [this]
      have hcop_ab : Nat.Coprime a b := by
        have h1 : Nat.Coprime r.num.natAbs r.den := r.reduced
        have h2 : r.num.natAbs = a := by
          have := Int.natAbs_of_nonneg hnum_r_pos.le
          omega
        rwa [h2] at h1
      have hvlog : (v : ℝ) * Real.log (M : ℝ) = (u : ℝ) * Real.log (r : ℝ) := by
        rw [hM_cast, hlog_eq, hq_cast]
        field_simp [Nat.cast_ne_zero.mpr hv_pos.ne']
      have hexp_eq : (M : ℝ) ^ v = (r : ℝ) ^ u := by
        have h1 := congrArg Real.exp hvlog
        rw [Real.exp_nat_mul, Real.exp_nat_mul, hM_cast,
          Real.exp_log hN_pos_R, Real.exp_log hr_pos_R, ← hM_cast] at h1
        exact h1
      have hcross_R : (M : ℝ) ^ v * (b : ℝ) ^ u = (a : ℝ) ^ u := by
        rw [hr_cast, div_pow] at hexp_eq
        have hbu_ne : (b : ℝ) ^ u ≠ 0 := pow_ne_zero u (Nat.cast_ne_zero.mpr hb_pos.ne')
        exact (eq_div_iff hbu_ne).mp hexp_eq
      have hcross_N : M ^ v * b ^ u = a ^ u := by exact_mod_cast hcross_R
      obtain ⟨p, hp_prime, hp_dvd_b⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
      have hp_dvd_au : p ∣ a ^ u := by
        rw [← hcross_N]
        exact dvd_mul_of_dvd_right (dvd_pow hp_dvd_b hu_pos.ne') _
      have hp_dvd_a : p ∣ a := hp_prime.dvd_of_dvd_pow hp_dvd_au
      have hp_dvd_one : p ∣ 1 := by
        rw [← hcop_ab.gcd_eq_one]
        exact Nat.dvd_gcd hp_dvd_a hp_dvd_b
      exact hp_prime.not_dvd_one hp_dvd_one
    · -- Subcase `g 1 ≠ 0, g 2 ≠ 0`: `N = r ^ β` for algebraic irrational `β`, contradicting Gelfond–Schneider.
      let c0 : ℚ := -(g 0 / g 2)
      let c1 : ℚ := -(g 1 / g 2)
      have hc1_ne : c1 ≠ 0 := by
        dsimp only [c1]
        exact neg_ne_zero.mpr (div_ne_zero hg1 hg2_ne)
      let β : ℝ := (c0 : ℝ) + (c1 : ℝ) * (r : ℝ) ^ (r : ℝ)
      have hlogN_eq : Real.log (N : ℝ) = β * Real.log (r : ℝ) := by
        have hc0_R : (c0 : ℝ) = -((g 0 : ℝ) / (g 2 : ℝ)) := by simp [c0]
        have hc1_R : (c1 : ℝ) = -((g 1 : ℝ) / (g 2 : ℝ)) := by simp [c1]
        dsimp only [β]
        rw [hc0_R, hc1_R]
        field_simp [hg2_ne_R]
        linarith
      have hpow_eq : (r : ℝ) ^ β = (N : ℝ) := by
        rw [Real.rpow_def_of_pos hr_pos_R, mul_comm, ← hlogN_eq, Real.exp_log hN_pos_R]
      have hr_alg : IsAlgebraic ℚ (r : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)
      have hβ_alg : IsAlgebraic ℚ β := by
        have hc0_alg : IsAlgebraic ℚ (c0 : ℝ) := by
          simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) c0)
        have hc1_alg : IsAlgebraic ℚ (c1 : ℝ) := by
          simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) c1)
        have hrr_alg : IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) := isAlgebraic_rat_rpow_self hr_pos
        exact (hc0_alg.isIntegral.add (hc1_alg.isIntegral.mul hrr_alg.isIntegral)).isAlgebraic
      have hβ_irr : Irrational β := by
        rintro ⟨q, hq⟩
        apply hrr_irr
        refine ⟨(q - c0) / c1, ?_⟩
        have hc1_ne_R : (c1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc1_ne
        push_cast
        rw [div_eq_iff hc1_ne_R]
        dsimp only [β] at hq
        linarith
      have htrans := PiTower.gelfond_schneider_real (r : ℝ) β hr_pos_R hr1_R.ne' hr_alg hβ_alg hβ_irr
      rw [hpow_eq] at htrans
      exact htrans (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ)))
  -- Now `g 2 = 0`, so `(g 0 + g 1 * r ^ r) * log r = 0`.
  rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hsum
  have hlin01 : (g 0 : ℝ) + (g 1 : ℝ) * (r : ℝ) ^ (r : ℝ) = 0 := by
    have hfac : ((g 0 : ℝ) + (g 1 : ℝ) * (r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ) = 0 := by
      linarith
    exact (mul_eq_zero.mp hfac).resolve_right hlogr_pos.ne'
  have hg1 : g 1 = 0 := by
    by_contra hg1_ne
    apply hrr_irr
    refine ⟨-(g 0 / g 1), ?_⟩
    have hg1_ne_R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1_ne
    push_cast
    field_simp [hg1_ne_R]
    linarith
  have hg0 : g 0 = 0 := by
    rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hlin01
    exact Rat.cast_eq_zero.mp hlin01
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-! ## Transcendence-Degree Helpers Over `ℝ` & Reference Target `T2.2` -/

/-- Upper bound on transcendence degree in `ℝ`: `IntermediateField.adjoin ℚ (Set.range f)` for
`f : Fin m → ℝ` has transcendence degree at most `m`. -/
theorem trdeg_adjoin_range_real_le {m : ℕ} (f : Fin m → ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range f)) ≤ (m : Cardinal) := by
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
  have hle : Algebra.trdeg ℚ K ≤ #(Set.range fK) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ (Set.range fK)
  exact hle.trans (by simpa using Cardinal.mk_range_le (f := fK))

/-- Adjoining a single `ℚ`-algebraic real element `α` does not increase transcendence degree over `ℚ`. -/
theorem trdeg_adjoin_insert_le_of_isAlgebraic {α : ℝ} (hα : IsAlgebraic ℚ α) (s : Set ℝ) :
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
    have hα_alg_Q : IsAlgebraic ℚ (⟨α, hα_mem_L⟩ : L) := by
      rcases hα with ⟨p, hp, hpeval⟩
      refine ⟨p, hp, ?_⟩
      apply L.val.injective
      have hmap := Polynomial.aeval_algHom_apply L.val (⟨α, hα_mem_L⟩ : L) p
      simpa [hpeval] using hmap.symm
    have hα_alg_K : IsAlgebraic K (⟨α, hα_mem_L⟩ : L) := hα_alg_Q.tower_top K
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

/-- **T2.2 (Reference only, conditional):** For every non-integer rational `r > 1` and every
integer `N ≥ 2`, the 3-tuple Schanuel instance at `(log r, r ^ r * log r, log N)` implies
`tetration r 4 ≠ N`. -/
theorem t2_2 : PiTower.FrozenRound3.T_T2_2 := by
  unfold PiTower.FrozenRound3.T_T2_2
  intro r hr1 hr_nonint N hN2 hSchanuel htet4
  let x : Fin 3 → ℝ :=
    ![Real.log (r : ℝ), (r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ), Real.log (N : ℝ)]
  have hlin : LinearIndependent ℚ x := t2_1a_iii r hr1 hr_nonint N hN2
  have htr_ge3 : ((3 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range fun i => Real.exp (x i))) :=
    hSchanuel hlin
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr1
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr_pos
  have hN_pos_R : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  -- Express `log N = r ^ (r ^ r) * log r` from `tetration r 4 = N`.
  have hlogN_eq : Real.log (N : ℝ) = ((r : ℝ) ^ ((r : ℝ) ^ (r : ℝ))) * Real.log (r : ℝ) := by
    rw [frozen_tetration_eq, PiTower.tetration_four, Real.rpow_def_of_pos hr_pos_R, mul_comm] at htet4
    have h1 := congrArg Real.log htet4
    rw [Real.log_exp] at h1
    exact h1.symm
  -- Show the 6-element Schanuel field lies inside `ℚ(r ^ r, log r, r ^ (r ^ r))`.
  let y : Fin 2 → ℝ := ![Real.log (r : ℝ), (r : ℝ) ^ ((r : ℝ) ^ (r : ℝ))]
  let α : ℝ := (r : ℝ) ^ (r : ℝ)
  let L := IntermediateField.adjoin ℚ (insert α (Set.range y))
  have hα_mem : α ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hy0_mem : Real.log (r : ℝ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have hy1_mem : (r : ℝ) ^ ((r : ℝ) ^ (r : ℝ)) ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  have hsub : IntermediateField.adjoin ℚ (Set.range x ∪ Set.range fun i => Real.exp (x i)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hy0_mem
      · exact L.mul_mem hα_mem hy0_mem
      · change Real.log (N : ℝ) ∈ L
        rw [hlogN_eq]
        exact L.mul_mem hy1_mem hy0_mem
    · fin_cases i
      · change Real.exp (Real.log (r : ℝ)) ∈ L
        rw [Real.exp_log hr_pos_R]
        exact L.algebraMap_mem r
      · change Real.exp ((r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ)) ∈ L
        rw [mul_comm, ← Real.rpow_def_of_pos hr_pos_R]
        exact hy1_mem
      · change Real.exp (Real.log (N : ℝ)) ∈ L
        rw [Real.exp_log hN_pos_R]
        exact L.algebraMap_mem (N : ℚ)
  have htr_le2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range fun i => Real.exp (x i))) ≤
      ((2 : ℕ) : Cardinal) := by
    have hmono : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range fun i => Real.exp (x i))) ≤
        Algebra.trdeg ℚ L :=
      trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub)
    have hα_alg : IsAlgebraic ℚ α := isAlgebraic_rat_rpow_self hr_pos
    exact hmono.trans ((trdeg_adjoin_insert_le_of_isAlgebraic hα_alg (Set.range y)).trans
      (trdeg_adjoin_range_real_le y))
  have h3_le_2 : ((3 : ℕ) : Cardinal) ≤ ((2 : ℕ) : Cardinal) := htr_ge3.trans htr_le2
  have h3_le_2_nat : (3 : ℕ) ≤ 2 := by exact_mod_cast h3_le_2
  omega

end PiTower.RationalTowers
