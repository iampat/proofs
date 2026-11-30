import Mathlib.Data.Int.Lemmas
import Mathlib.Topology.Algebra.Order.Floor
import PiTower.Verified.Defs
import PiTower.Verified.IrrationalityMeasureCertificate
import PiTower.Verified.MoonshotFourExpAndTowerReductions

/-!
# Round 8 Wave 1 (`w1_b2_pipi_backward_lean`): Backward Reductions for `Irrational (Real.pi ^ Real.pi)`

Track B (`pi_pow_pi_irrational`), Niche `N1_backward_reduction`.

Formalizes two families of clean, premise-free backward reductions to `Irrational (Real.pi ^ Real.pi)`
(and `Transcendental ℚ (Real.pi ^ Real.pi)` for the Schanuel subspace reduction) in namespace
`PiTower.Staging.W1B2PiPiBackward`:

1. **Premise-Free Single-Subspace Schanuel Reduction on `V = span_ℚ {I * π, log π, π * log π}`:**
   - Defines `piPowPiSubspace = Submodule.span ℚ {I * π, log π, π * log π}` and proves
     `finrank_piPowPiSubspace : Module.finrank ℚ piPowPiSubspace = 3` unconditionally (discharging
     linear independence internally via transcendence of `π` and `log π ≠ 0`).
   - Proves `transcendental_pi_pow_pi_of_subspace_schanuel` and
     `irrational_pi_pow_pi_of_subspace_schanuel` directly from the single-subspace inequality
     `(Module.finrank ℚ piPowPiSubspace : Cardinal) ≤ trdeg_ℚ ℚ(V ∪ exp '' V)` (and equivalently
     from Zilber's predimension `δ_{ℚ̄}(V) ≥ 0`), with **zero linear-independence premises**.
   - Includes `O3` negative-control witness `o3_decoy_base_two_subspace_finrank_two`: at the
     integer decoy `x = 2` (`2 ^ 2 = 4 ∈ ℚ`), `span_ℚ {I * π, log 2, 2 * log 2}` collapses to
     `finrank = 2`, so the single-subspace Schanuel inequality does not yield a false contradiction.

2. **Explicit Analytic / Diophantine & Logarithmic Irrationality Criteria for `Real.pi ^ Real.pi`:**
   - **Integer linear forms (with bidirectional Dirichlet equivalence):**
     `irrational_pi_pow_pi_of_linear_forms` and `irrational_pi_pow_pi_iff_linear_forms`
     (`∃ a b : ℕ → ℤ` with `a_n * π^π - b_n ≠ 0` and `|a_n * π^π - b_n| → 0`), plus a `2 × 2`
     nonsingular integer cocycle reduction `irrational_pi_pow_pi_of_nonsingular_cocycle`.
   - **Positive-rational log exclusion (`π * log π ∉ {log(a/b) : a, b ∈ ℕ+}`):**
     `irrational_pi_pow_pi_of_pi_mul_log_pi_not_mem_log_pos_rat`, coprime `1 < a / b` sharpening
     `irrational_pi_pow_pi_of_not_coprime_log_ratio`, and exact `↔` characterization
     `irrational_pi_pow_pi_iff_pi_mul_log_pi_not_mem_log_pos_rat`.
   - **Log-ratio `π⁻¹ * ℤ` period exclusion (`log π / log q ∉ π⁻¹ * ℤ`):**
     `irrational_pi_pow_pi_of_log_pi_div_log_rat_not_mem_inv_pi_zmul` and exact `↔`
     characterization `irrational_pi_pow_pi_iff_log_pi_div_log_rat_not_mem_inv_pi_zmul`.
-/

namespace PiTower.Staging.W1B2PiPiBackward

open scoped Cardinal
open Filter PiTower.FrozenRound4 PiTower.AsymmetricGelfondAndBarrierLw
  PiTower.BarrierSchanuelDefectAndEulerGs PiTower.MoonshotFourExpAndTowerReductions

/-! ## Part 1: Single-Subspace Schanuel Reduction on `V = span_ℚ {I * π, log π, π * log π}` -/

/-- The complex `ℚ`-subspace `V = span_ℚ {I * π, log π, π * log π}` attached to `π ^ π`. -/
noncomputable def piPowPiSubspace : Submodule ℚ ℂ :=
  Submodule.span ℚ
    {Complex.I * (Real.pi : ℂ),
     ((Real.log Real.pi : ℝ) : ℂ),
     ((Real.pi * Real.log Real.pi : ℝ) : ℂ)}

/-- Identification of the set-literal span `piPowPiSubspace` with `span_ℚ (range piPowPiExponents)`. -/
theorem piPowPiSubspace_eq_span_range :
    piPowPiSubspace = Submodule.span ℚ (Set.range piPowPiExponents) := by
  unfold piPowPiSubspace
  congr 1
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

instance finiteDimensional_piPowPiSubspace : FiniteDimensional ℚ piPowPiSubspace := by
  rw [piPowPiSubspace_eq_span_range]
  exact FiniteDimensional.span_of_finite ℚ (Set.finite_range piPowPiExponents)

/-- Unconditional dimension `dim_ℚ V = 3` of `V = span_ℚ {I * π, log π, π * log π}`, proved
without any external linear-independence hypothesis. -/
theorem finrank_piPowPiSubspace : Module.finrank ℚ piPowPiSubspace = 3 := by
  rw [piPowPiSubspace_eq_span_range, finrank_span_eq_card linIndep_piPowPiExponents,
    Fintype.card_fin]

/-- Single-subspace Schanuel inequality over `ℚ` on `V = span_ℚ {I * π, log π, π * log π}`
with **no linear-independence premise**: `finrank_ℚ V ≤ trdeg_ℚ ℚ(V ∪ exp '' V)`. -/
def SingleSubspaceSchanuelPiPowPi : Prop :=
  (Module.finrank ℚ piPowPiSubspace : Cardinal) ≤
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((piPowPiSubspace : Set ℂ) ∪ Complex.exp '' (piPowPiSubspace : Set ℂ)))

/-- Single-subspace Zilber predimension non-negativity `δ_{ℚ̄}(V) ≥ 0` on
`V = span_ℚ {I * π, log π, π * log π}` with **no linear-independence premise**. -/
def SingleSubspaceZilberPredimPiPowPi : Prop :=
  ZilberPredimNonnegOverQBar
    (D := ⊤) (fun x => complexExpUnit x.1) piPowPiSubspace le_top

private theorem expGraphSet_piPowPiSubspace_eq :
    expGraphSet (D := ⊤) (fun x => complexExpUnit x.1) piPowPiSubspace le_top =
      (piPowPiSubspace : Set ℂ) ∪ Complex.exp '' (piPowPiSubspace : Set ℂ) := by
  ext w
  simp only [expGraphSet, Set.mem_union, Set.mem_range, Set.mem_image, Subtype.exists]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩

/-- Exact equivalence between the `ℚ`-subspace Schanuel bound on `piPowPiSubspace`, Zilber's
predimension bound `δ_{ℚ̄}(V) ≥ 0`, and `SchanuelAt piPowPiExponents`. -/
theorem singleSubspaceSchanuel_iff_zilberPredim :
    SingleSubspaceSchanuelPiPowPi ↔ SingleSubspaceZilberPredimPiPowPi := by
  unfold SingleSubspaceSchanuelPiPowPi SingleSubspaceZilberPredimPiPowPi ZilberPredimNonnegOverQBar
  rw [← Module.finrank_eq_rank ℚ piPowPiSubspace, expGraphSet_piPowPiSubspace_eq,
    PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq]

/-- Bridge between the premise-free subspace inequality `SingleSubspaceSchanuelPiPowPi` and
the 3-tuple inequality `SchanuelAt piPowPiExponents`. -/
theorem singleSubspaceSchanuel_iff_schanuelAt3 :
    SingleSubspaceSchanuelPiPowPi ↔ PiTower.SchanuelAt piPowPiExponents := by
  have htr_eq :
      Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            ((piPowPiSubspace : Set ℂ) ∪ Complex.exp '' (piPowPiSubspace : Set ℂ))) =
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range piPowPiExponents ∪ Set.range (Complex.exp ∘ piPowPiExponents))) := by
    rw [← expGraphSet_piPowPiSubspace_eq, piPowPiSubspace_eq_span_range,
      ← PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq,
      trdeg_expGraphSet_span_eq complexExpUnit (by ext; simp [complexExpUnit])
        (fun a b => by ext; simp [complexExpUnit, Complex.exp_add]) piPowPiExponents,
      PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq]
    rfl
  unfold SingleSubspaceSchanuelPiPowPi PiTower.SchanuelAt
  rw [finrank_piPowPiSubspace, htr_eq]
  exact ⟨fun h _ => h, fun h => h linIndep_piPowPiExponents⟩

/-- **Backward Reduction 1a (Premise-Free Single-Subspace Schanuel ⇒ Transcendence of `π^π`):**
The single-subspace Schanuel inequality on `V = span_ℚ {I * π, log π, π * log π}` (with zero
linear-independence hypotheses) implies `Transcendental ℚ (Real.pi ^ Real.pi)`. -/
theorem transcendental_pi_pow_pi_of_subspace_schanuel
    (hV : SingleSubspaceSchanuelPiPowPi) :
    Transcendental ℚ (Real.pi ^ Real.pi) :=
  schanuelAt3_implies_transcendental_pi_pow_pi (singleSubspaceSchanuel_iff_schanuelAt3.mp hV)

/-- **Backward Reduction 1b (Premise-Free Single-Subspace Schanuel ⇒ Irrationality of `π^π`):**
The single-subspace Schanuel inequality on `V = span_ℚ {I * π, log π, π * log π}` (with zero
linear-independence hypotheses) implies `Irrational (Real.pi ^ Real.pi)`. -/
theorem irrational_pi_pow_pi_of_subspace_schanuel
    (hV : SingleSubspaceSchanuelPiPowPi) :
    Irrational (Real.pi ^ Real.pi) :=
  (transcendental_pi_pow_pi_of_subspace_schanuel hV).irrational

/-- Explicit 3-lower-bound form on `V = span_ℚ {I * π, log π, π * log π}` implying both
transcendence and irrationality of `π^π`. -/
theorem irrational_pi_pow_pi_of_subspace_trdeg_ge_three
    (h3 : (3 : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((piPowPiSubspace : Set ℂ) ∪ Complex.exp '' (piPowPiSubspace : Set ℂ)))) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∧ Irrational (Real.pi ^ Real.pi) := by
  have hV : SingleSubspaceSchanuelPiPowPi := by
    unfold SingleSubspaceSchanuelPiPowPi
    rwa [finrank_piPowPiSubspace]
  have htr := transcendental_pi_pow_pi_of_subspace_schanuel hV
  exact ⟨htr, htr.irrational⟩

/-- Zilber predimension `δ_{ℚ̄}(V) ≥ 0` on `V = span_ℚ {I * π, log π, π * log π}` implies both
`Transcendental ℚ (Real.pi ^ Real.pi)` and `Irrational (Real.pi ^ Real.pi)`. -/
theorem irrational_pi_pow_pi_of_zilber_predim
    (hZ : SingleSubspaceZilberPredimPiPowPi) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∧ Irrational (Real.pi ^ Real.pi) := by
  have htr := transcendental_pi_pow_pi_of_subspace_schanuel
    (singleSubspaceSchanuel_iff_zilberPredim.mpr hZ)
  exact ⟨htr, htr.irrational⟩

/-- **`O3` Negative-Control Decoy (`x = 2`, `2^2 = 4 ∈ ℚ`):**
Replacing `π` in the log slots by the integer decoy `2` (`2 ^ 2 = 4`) drops the dimension of
`span_ℚ {I * π, log 2, 2 * log 2}` from `3` to `2`, confirming that the single-subspace Schanuel
inequality does not trigger a false `3 ≤ 2` contradiction on integer bases. -/
theorem o3_decoy_base_two_subspace_finrank_two :
    Module.finrank ℚ
      (Submodule.span ℚ
        ({Complex.I * (Real.pi : ℂ),
          ((Real.log 2 : ℝ) : ℂ),
          (((2 : ℝ) * Real.log 2 : ℝ) : ℂ)} : Set ℂ)) = 2 := by
  let pair : Fin 2 → ℂ := ![Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)]
  have hspan_eq :
      Submodule.span ℚ
        ({Complex.I * (Real.pi : ℂ),
          ((Real.log 2 : ℝ) : ℂ),
          (((2 : ℝ) * Real.log 2 : ℝ) : ℂ)} : Set ℂ) =
      Submodule.span ℚ (Set.range pair) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro z (rfl | rfl | rfl)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · have h2 : (((2 : ℝ) * Real.log 2 : ℝ) : ℂ) = (2 : ℚ) • ((Real.log 2 : ℝ) : ℂ) := by
          rw [Rat.smul_def, Complex.ofReal_mul]
          norm_num
        rw [h2]
        exact Submodule.smul_mem _ (2 : ℚ) (Submodule.subset_span ⟨1, rfl⟩)
    · rw [Submodule.span_le]
      rintro z ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hli : LinearIndependent ℚ pair := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) + (g 1 : ℂ) * ((Real.log 2 : ℝ) : ℂ) = 0 := by
      simpa [pair, Fin.sum_univ_two, Rat.smul_def] using hg
    have him := congrArg Complex.im hsum
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
      Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul,
      Complex.zero_im, Complex.zero_re] at him hre
    have hg0 : g 0 = 0 :=
      Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hg1 : g 1 = 0 :=
      Rat.cast_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right hlog2_ne)
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_fin]

/-! ## Part 2: Explicit Analytic / Diophantine & Logarithmic Irrationality Criteria for `π^π` -/

/-- **Backward Reduction 2a (Integer Linear Forms Criterion for `π^π`):**
If integer linear forms `a_n * (π ^ π) - b_n` are nonzero infinitely often and tend to `0`,
then `Real.pi ^ Real.pi` is irrational. -/
theorem irrational_pi_pow_pi_of_linear_forms
    (a b : ℕ → ℤ)
    (hne : ∀ N : ℕ, ∃ n ≥ N, (a n : ℝ) * (Real.pi ^ Real.pi) - (b n : ℝ) ≠ 0)
    (hlim : Tendsto (fun n => |(a n : ℝ) * (Real.pi ^ Real.pi) - (b n : ℝ)|) atTop (nhds 0)) :
    Irrational (Real.pi ^ Real.pi) :=
  PiTower.IrrationalityMeasureCertificate.irrational_of_linear_forms (Real.pi ^ Real.pi) b a hne hlim

/-- **Exact Bidirectional Dirichlet Linear-Forms Characterization of `Irrational (π^π)`:**
`Real.pi ^ Real.pi` is irrational if and only if there exist integer sequences `a, b : ℕ → ℤ`
with `a_n * (π ^ π) - b_n ≠ 0` for all `n` and `|a_n * (π ^ π) - b_n| → 0`. -/
theorem irrational_pi_pow_pi_iff_linear_forms :
    Irrational (Real.pi ^ Real.pi) ↔
      ∃ a b : ℕ → ℤ,
        (∀ n : ℕ, (a n : ℝ) * (Real.pi ^ Real.pi) - (b n : ℝ) ≠ 0) ∧
        Tendsto (fun n => |(a n : ℝ) * (Real.pi ^ Real.pi) - (b n : ℝ)|) atTop (nhds 0) := by
  constructor
  · intro hirr
    set θ : ℝ := Real.pi ^ Real.pi
    -- Dirichlet pigeonhole at each scale `M = n + 1`:
    have hex : ∀ n : ℕ, ∃ a₀ b₀ : ℤ,
        (a₀ : ℝ) * θ - (b₀ : ℝ) ≠ 0 ∧ |(a₀ : ℝ) * θ - (b₀ : ℝ)| < 1 / ((n + 1 : ℕ) : ℝ) := by
      intro n
      let M : ℕ := n + 1
      have hM_pos : 0 < M := Nat.succ_pos n
      have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      let u : Fin (M + 1) → ℝ := fun k => Int.fract ((k.1 : ℝ) * θ)
      have hbin_lt : ∀ k : Fin (M + 1), (⌊(M : ℝ) * u k⌋).toNat < M := by
        intro k
        have hnonneg : 0 ≤ (M : ℝ) * u k := mul_nonneg hM_pos_R.le (Int.fract_nonneg _)
        have hlt_R : (M : ℝ) * u k < ((M : ℤ) : ℝ) := by
          simpa using mul_lt_of_lt_one_right hM_pos_R (Int.fract_lt_one _)
        have hfl_nonneg : 0 ≤ ⌊(M : ℝ) * u k⌋ := Int.floor_nonneg.mpr hnonneg
        have hfl_lt : ⌊(M : ℝ) * u k⌋ < (M : ℤ) := Int.floor_lt.mpr hlt_R
        omega
      let f : Fin (M + 1) → Fin M := fun k => ⟨(⌊(M : ℝ) * u k⌋).toNat, hbin_lt k⟩
      obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
      have hfl_eq : ⌊(M : ℝ) * u i⌋ = ⌊(M : ℝ) * u j⌋ := by
        have hnat_eq : (⌊(M : ℝ) * u i⌋).toNat = (⌊(M : ℝ) * u j⌋).toNat :=
          congrArg Fin.val hfeq
        have hi0 : 0 ≤ ⌊(M : ℝ) * u i⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg hM_pos_R.le (Int.fract_nonneg _))
        have hj0 : 0 ≤ ⌊(M : ℝ) * u j⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg hM_pos_R.le (Int.fract_nonneg _))
        omega
      have hi_lo : (⌊(M : ℝ) * u i⌋ : ℝ) ≤ (M : ℝ) * u i := Int.floor_le _
      have hi_hi : (M : ℝ) * u i < (⌊(M : ℝ) * u i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hj_lo : (⌊(M : ℝ) * u i⌋ : ℝ) ≤ (M : ℝ) * u j := by
        rw [hfl_eq]; exact Int.floor_le _
      have hj_hi : (M : ℝ) * u j < (⌊(M : ℝ) * u i⌋ : ℝ) + 1 := by
        rw [hfl_eq]; exact Int.lt_floor_add_one _
      have habs_M : |(M : ℝ) * (u i - u j)| < 1 := by
        rw [mul_sub, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have habs_u : |u i - u j| < 1 / (M : ℝ) := by
        rw [abs_mul, abs_of_pos hM_pos_R] at habs_M
        exact (lt_div_iff₀' hM_pos_R).mpr habs_M
      let a₀ : ℤ := (i.1 : ℤ) - (j.1 : ℤ)
      let b₀ : ℤ := ⌊(i.1 : ℝ) * θ⌋ - ⌊(j.1 : ℝ) * θ⌋
      have ha₀_ne : a₀ ≠ 0 := by
        intro h0
        apply hij
        apply Fin.ext
        omega
      have hlin_eq : (a₀ : ℝ) * θ - (b₀ : ℝ) = u i - u j := by
        dsimp only [a₀, b₀, u, Int.fract]
        push_cast
        ring
      have hlin_ne : (a₀ : ℝ) * θ - (b₀ : ℝ) ≠ 0 := by
        intro h0
        have haR : (a₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha₀_ne
        apply hirr
        refine ⟨(b₀ : ℚ) / (a₀ : ℚ), ?_⟩
        push_cast
        field_simp [haR]
        linarith
      refine ⟨a₀, b₀, hlin_ne, ?_⟩
      rwa [hlin_eq]
    choose a b hne hlt using hex
    refine ⟨a, b, hne, ?_⟩
    refine squeeze_zero (fun n => abs_nonneg _)
      (fun n => (hlt n).le.trans (by push_cast; rfl))
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)))
  · rintro ⟨a, b, hne, hlim⟩
    exact irrational_pi_pow_pi_of_linear_forms a b (fun N => ⟨N, le_rfl, hne N⟩) hlim

/-- **Backward Reduction 2b (`2 × 2` Nonsingular Integer Cocycle Criterion for `π^π`):**
If a sequence `P_n` of nonsingular `2 × 2` integer matrices satisfies
`|P_n i 1 * (π ^ π) - P_n i 0| ≤ C_r * exp(-τ * n)` (`τ > 0`) for both rows `i ∈ Fin 2`,
then `Real.pi ^ Real.pi` is irrational. -/
theorem irrational_pi_pow_pi_of_nonsingular_cocycle
    (P : ℕ → Matrix (Fin 2) (Fin 2) ℤ)
    (τ C_r : ℝ) (hτ : 0 < τ)
    (hdet : ∀ n : ℕ, (P n).det ≠ 0)
    (hdecay : ∀ (n : ℕ) (i : Fin 2),
      |(P n i 1 : ℝ) * (Real.pi ^ Real.pi) - (P n i 0 : ℝ)| ≤ C_r * Real.exp (-τ * (n : ℝ))) :
    Irrational (Real.pi ^ Real.pi) :=
  PiTower.IrrationalityMeasureCertificate.cmf_irrational_of_pos_tau
    (Real.pi ^ Real.pi) P τ C_r hτ hdet hdecay

private theorem one_lt_pi_pow_pi : (1 : ℝ) < Real.pi ^ Real.pi := by
  simpa [PiTower.tetration_two] using PiTower.one_lt_tetration_pi (n := 2) (by decide)

private theorem pi_pow_pi_pos : (0 : ℝ) < Real.pi ^ Real.pi :=
  lt_trans zero_lt_one one_lt_pi_pow_pi

/-- **Backward Reduction 2c (`π * log π ∉ {log(a / b) : a, b ∈ ℕ+}` ⇒ `Irrational (π^π)`):**
If `π * log π` is never equal to `log(a / b)` for positive naturals `a, b > 0`, then
`Real.pi ^ Real.pi` is irrational. -/
theorem irrational_pi_pow_pi_of_pi_mul_log_pi_not_mem_log_pos_rat
    (h : Real.pi * Real.log Real.pi ∉
      {w : ℝ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ w = Real.log ((a : ℝ) / (b : ℝ))}) :
    Irrational (Real.pi ^ Real.pi) := by
  rintro ⟨q, hq⟩
  have hq_gt_one_R : (1 : ℝ) < (q : ℝ) := by
    rw [hq]; exact one_lt_pi_pow_pi
  have hq_pos_R : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hq_gt_one_R
  have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos_R
  have hnum_pos_Z : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
  let a : ℕ := q.num.toNat
  let b : ℕ := q.den
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := q.pos
  have ha_cast : (a : ℝ) = (q.num : ℝ) := by
    have hZ : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos_Z.le
    exact_mod_cast hZ
  have hq_eq_div : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [ha_cast, Rat.cast_def]
  apply h
  refine ⟨a, b, ha_pos, hb_pos, ?_⟩
  have hlog := congrArg Real.log hq.symm
  rw [Real.rpow_def_of_pos Real.pi_pos, Real.log_exp, mul_comm, hq_eq_div] at hlog
  exact hlog

/-- Sharpened coprime log-ratio reduction: to prove `Irrational (Real.pi ^ Real.pi)`, it suffices
to rule out `π * log π = log(a / b)` for coprime positive integers with `1 ≤ b < a`. -/
theorem irrational_pi_pow_pi_of_not_coprime_log_ratio
    (h : ∀ a b : ℕ, 0 < b → b < a → Nat.Coprime a b →
      Real.pi * Real.log Real.pi ≠ Real.log ((a : ℝ) / (b : ℝ))) :
    Irrational (Real.pi ^ Real.pi) := by
  rintro ⟨q, hq⟩
  have hq_gt_one_R : (1 : ℝ) < (q : ℝ) := by rw [hq]; exact one_lt_pi_pow_pi
  have hq_gt_one : (1 : ℚ) < q := by exact_mod_cast hq_gt_one_R
  have hq_pos : (0 : ℚ) < q := lt_trans zero_lt_one hq_gt_one
  have hnum_pos_Z : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
  let a : ℕ := q.num.toNat
  let b : ℕ := q.den
  have ha_Z : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos_Z.le
  have hb_pos : 0 < b := q.pos
  have hq_eq_div : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    have ha_R : (a : ℝ) = (q.num : ℝ) := by exact_mod_cast ha_Z
    rw [ha_R, Rat.cast_def]
  have hba : b < a := by
    have hb_lt_a_R : (b : ℝ) < (a : ℝ) :=
      (one_lt_div (Nat.cast_pos.mpr hb_pos)).mp (hq_eq_div ▸ hq_gt_one_R)
    exact_mod_cast hb_lt_a_R
  have hcop : Nat.Coprime a b := by
    have h1 : q.num.natAbs = a := by omega
    rw [← h1]
    exact q.reduced
  have hlog := congrArg Real.log hq.symm
  rw [Real.rpow_def_of_pos Real.pi_pos, Real.log_exp, mul_comm, hq_eq_div] at hlog
  exact h a b hb_pos hba hcop hlog

/-- **Exact Bidirectional Log-Ratio Characterization (`π * log π ∉ {log(a/b) : a, b ∈ ℕ+}`):** -/
theorem irrational_pi_pow_pi_iff_pi_mul_log_pi_not_mem_log_pos_rat :
    Irrational (Real.pi ^ Real.pi) ↔
      Real.pi * Real.log Real.pi ∉
        {w : ℝ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ w = Real.log ((a : ℝ) / (b : ℝ))} := by
  refine ⟨?_, irrational_pi_pow_pi_of_pi_mul_log_pi_not_mem_log_pos_rat⟩
  rintro hirr ⟨a, b, ha, hb, hlog⟩
  have hab_pos : (0 : ℝ) < (a : ℝ) / (b : ℝ) :=
    div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hexp := congrArg Real.exp hlog
  rw [mul_comm, ← Real.rpow_def_of_pos Real.pi_pos, Real.exp_log hab_pos] at hexp
  apply hirr
  refine ⟨(a : ℚ) / (b : ℚ), ?_⟩
  push_cast
  exact hexp.symm

/-- **Backward Reduction 2d (`log π / log q ∉ π⁻¹ * ℤ` ⇒ `Irrational (π^π)`):**
If `log π / log q ≠ π⁻¹ * k` for every rational `q > 1` and integer `k ∈ ℤ` (indeed `k = 1`
already suffices), then `Real.pi ^ Real.pi` is irrational. -/
theorem irrational_pi_pow_pi_of_log_pi_div_log_rat_not_mem_inv_pi_zmul
    (h : ∀ q : ℚ, 1 < q → ∀ k : ℤ,
      Real.log Real.pi / Real.log (q : ℝ) ≠ Real.pi⁻¹ * (k : ℝ)) :
    Irrational (Real.pi ^ Real.pi) := by
  rintro ⟨q, hq⟩
  have hq_gt_one_R : (1 : ℝ) < (q : ℝ) := by rw [hq]; exact one_lt_pi_pow_pi
  have hq_gt_one : (1 : ℚ) < q := by exact_mod_cast hq_gt_one_R
  have hlogq_ne : Real.log (q : ℝ) ≠ 0 := (Real.log_pos hq_gt_one_R).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlog := congrArg Real.log hq.symm
  rw [Real.rpow_def_of_pos Real.pi_pos, Real.log_exp, mul_comm] at hlog
  apply h q hq_gt_one 1
  rw [Int.cast_one, mul_one]
  field_simp [hlogq_ne, hpi_ne]
  linarith

/-- **Exact Bidirectional Period-Ratio Characterization (`log π / log q ∉ π⁻¹ * ℤ`):**
`Real.pi ^ Real.pi` is irrational if and only if for every positive rational `q ≠ 1` and every
`k ∈ ℤ`, `Real.log Real.pi / Real.log (q : ℝ) ≠ Real.pi⁻¹ * (k : ℝ)`. -/
theorem irrational_pi_pow_pi_iff_log_pi_div_log_rat_not_mem_inv_pi_zmul :
    Irrational (Real.pi ^ Real.pi) ↔
      ∀ q : ℚ, 0 < q → q ≠ 1 → ∀ k : ℤ,
        Real.log Real.pi / Real.log (q : ℝ) ≠ Real.pi⁻¹ * (k : ℝ) := by
  constructor
  · intro hirr q hq_pos hq_ne1 k heq
    have hq_pos_R : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq_pos
    have hq_ne1_R : (q : ℝ) ≠ 1 := by exact_mod_cast hq_ne1
    have hlogq_ne : Real.log (q : ℝ) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one hq_pos_R hq_ne1_R
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hprod : Real.pi * Real.log Real.pi = (k : ℝ) * Real.log (q : ℝ) := by
      have h1 : Real.log Real.pi * Real.pi = (k : ℝ) * Real.log (q : ℝ) := by
        field_simp [hlogq_ne, hpi_ne] at heq
        linarith
      linarith
    have hexp := congrArg Real.exp hprod
    have hlhs : Real.exp (Real.pi * Real.log Real.pi) = Real.pi ^ Real.pi := by
      rw [Real.rpow_def_of_pos Real.pi_pos, mul_comm]
    have hrhs : Real.exp ((k : ℝ) * Real.log (q : ℝ)) = ((q ^ k : ℚ) : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hq_pos_R, Real.rpow_intCast, Rat.cast_zpow]
    rw [hlhs, hrhs] at hexp
    exact hirr ⟨q ^ k, hexp.symm⟩
  · intro h
    refine irrational_pi_pow_pi_of_log_pi_div_log_rat_not_mem_inv_pi_zmul ?_
    intro q hq1 k
    exact h q (lt_trans zero_lt_one hq1) hq1.ne' k

end PiTower.Staging.W1B2PiPiBackward
