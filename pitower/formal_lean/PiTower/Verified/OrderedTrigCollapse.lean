import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import PiTower.Verified.FrozenRound4
import PiTower.Verified.OrderedExpBarrier
import PiTower.Verified.RealSuperRootBarrier

/-!
# Ordered Shepherdson Fin-Collapse & Trigonometric Standard-Part Barrier Collapse
(`PiTower.Verified.OrderedTrigCollapse`)

Formalizes the complete ordered-field collapse dichotomy (Sections 2–4 of
`curriculum_memory/ORDERED_EXP_BARRIER_STUDY.md`):

1. **Non-Archimedean Shepherdson Fin-Collapse (`FinSubring`, `shepherdson_fin_eq_int_cast`,
   `tower_three_four_shepherdson_iff_int_cast`):** Over ANY strictly ordered field `R` (without
   assuming `Archimedean R`) with Shepherdson integer part `Z`, every archimedean-bounded element
   of `Z` is a standard integer (`Z ∩ FinSubring R = range Int.cast`). For any strictly increasing
   exponential homomorphism `E : R → R` and `3 < π_R < 4`, `towerE E ℓ 4` is archimedean-bounded
   between standard integers `natTetration 3 4` and `natTetration 4 4`, so
   `towerE E ℓ 4 ∈ Z ↔ ∃ N : ℤ, towerE E ℓ 4 = N`.
2. **Canonical Standard Part & Monotone-Exp Forcing (`standardPart`,
   `ordered_barrier_standard_part_collapse`, `standard_part_forcing_of_monotone_exp`):**
   Constructs the canonical monotone standard-part ring homomorphism `standardPart : FinSubring R →+* ℝ`,
   proves the abstract `st : B →+* ℝ` barrier collapse theorem, and proves unconditionally that
   for ANY strictly increasing homomorphism `E : R → R` with `E ℓ = ϖ`, `1 < standardPart ϖ`, and
   `towerE E ℓ 4 = N`, the standard part satisfies `tetration (standardPart ϖ) 4 = N` in `ℝ`
   (forcing `standardPart ϖ = t_N` when `3 < standardPart ϖ < 4`).
3. **Quadratic Trigonometric Taylor Collapse (`trig_taylor_forces_st_eq_exp`,
   `trig_taylor_forces_st_pi_eq_real_pi`, `ordered_trig_collapse_int`,
   `ordered_trig_collapse_shepherdson`):** Adding the single quadratic trigonometric Taylor
   condition `(C x - 1)^2 + (S x - x)^2 ≤ x^4` for `|x| ≤ 1` forces
   `standardPart (C x) + I * standardPart (S x) = Complex.exp (I * standardPart x)` on
   `FinSubring R`, hence `standardPart π_R = Real.pi` whenever `3 < π_R < 4` and
   `C π_R = -1, S π_R = 0`, collapsing `towerE E ℓ 4 ∈ Z` directly to
   `∃ N : ℤ, tetration Real.pi 4 = N` in standard `ℝ`.
4. **Sharpness Witness (`decoupled_trig_model_without_T_trig`):** Dropping the quadratic Taylor
   condition allows the decoupled real model `(ℝ, Real.exp, cos(b·), sin(b·), t_N)` with
   `b = Real.pi / t_N`, which satisfies every other ordered exponential and circle law with
   `3 < t_N < 4` and `towerE Real.exp (Real.log t_N) 4 = N ∈ ℤ`.
-/

namespace PiTower.OrderedTrigCollapse

open PiTower.FrozenRound4

/-! ## Section 1: Archimedean-Bounded Subring `FinSubring` & Shepherdson Fin-Collapse -/

section FinSubringAndShepherdson

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The subring `FinSubring R` of archimedean-bounded elements `{x : R | ∃ M : ℕ, |x| ≤ M}`
in an arbitrary strictly ordered field `R`. -/
def FinSubring (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] : Subring R where
  carrier := {x : R | ∃ M : ℕ, |x| ≤ (M : R)}
  mul_mem' := by
    rintro x y ⟨Mx, hx⟩ ⟨My, hy⟩
    refine ⟨Mx * My, ?_⟩
    rw [abs_mul]
    push_cast
    exact mul_le_mul hx hy (abs_nonneg y) (Nat.cast_nonneg Mx)
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro x y ⟨Mx, hx⟩ ⟨My, hy⟩
    refine ⟨Mx + My, ?_⟩
    have hadd : |x + y| ≤ |x| + |y| := abs_add_le x y
    push_cast
    linarith
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨M, hx⟩
    exact ⟨M, by simpa [abs_neg] using hx⟩

theorem mem_finSubring_iff (x : R) : x ∈ FinSubring R ↔ ∃ M : ℕ, |x| ≤ (M : R) := Iff.rfl

theorem intCast_mem_finSubring (n : ℤ) : (n : R) ∈ FinSubring R := by
  refine ⟨n.natAbs, ?_⟩
  rw [abs_le]
  have h1 : -((n.natAbs : ℕ) : ℤ) ≤ n := by omega
  have h2 : n ≤ ((n.natAbs : ℕ) : ℤ) := by omega
  exact ⟨by simpa only [Int.cast_neg, Int.cast_natCast] using (Int.cast_le (R := R)).mpr h1,
         by simpa only [Int.cast_natCast] using (Int.cast_le (R := R)).mpr h2⟩

theorem ratCast_mem_finSubring (q : ℚ) : (q : R) ∈ FinSubring R := by
  refine ⟨q.num.natAbs, ?_⟩
  have hden_ge1 : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.pos
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := lt_of_lt_of_le zero_lt_one hden_ge1
  have hnum_le : -(q.num.natAbs : ℚ) ≤ (q.num : ℚ) ∧ (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
    have h1 : -((q.num.natAbs : ℕ) : ℤ) ≤ q.num := by omega
    have h2 : q.num ≤ ((q.num.natAbs : ℕ) : ℤ) := by omega
    exact ⟨by simpa only [Int.cast_neg, Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr h1,
           by simpa only [Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr h2⟩
  have hq_bounds : -(q.num.natAbs : ℚ) ≤ q ∧ q ≤ (q.num.natAbs : ℚ) := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    constructor
    · conv_rhs => rw [hq_eq]
      rw [le_div_iff₀ hden_pos]
      nlinarith
    · conv_lhs => rw [hq_eq]
      rw [div_le_iff₀ hden_pos]
      nlinarith
  rw [abs_le]
  exact ⟨by simpa only [Rat.cast_neg, Rat.cast_natCast] using (Rat.cast_le (K := R)).mpr hq_bounds.1,
         by simpa only [Rat.cast_natCast] using (Rat.cast_le (K := R)).mpr hq_bounds.2⟩

theorem mem_finSubring_of_bounds {x : R} {a b : ℤ} (ha : (a : R) ≤ x) (hb : x ≤ (b : R)) :
    x ∈ FinSubring R := by
  refine ⟨max a.natAbs b.natAbs, ?_⟩
  rw [abs_le]
  have h1 : -((max a.natAbs b.natAbs : ℕ) : ℤ) ≤ a := by omega
  have h2 : b ≤ ((max a.natAbs b.natAbs : ℕ) : ℤ) := by omega
  have ha_le : -((max a.natAbs b.natAbs : ℕ) : R) ≤ (a : R) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using (Int.cast_le (R := R)).mpr h1
  have hb_le : (b : R) ≤ ((max a.natAbs b.natAbs : ℕ) : R) := by
    simpa only [Int.cast_natCast] using (Int.cast_le (R := R)).mpr h2
  exact ⟨le_trans ha_le ha, le_trans hb hb_le⟩

/-- **Non-Archimedean Shepherdson Fin-Collapse (Theorem 2.1):**
In ANY strictly ordered field `R` (no `Archimedean R` needed) with Shepherdson integer part `Z`,
every archimedean-bounded element of `Z` is a standard integer. -/
theorem shepherdson_fin_eq_int_cast {Z : Subring R} (hZ : IsShepherdsonIntegerPart Z)
    {z : R} (hz : z ∈ Z) (hfin : z ∈ FinSubring R) :
    ∃ n : ℤ, z = (n : R) := by
  classical
  rcases hfin with ⟨M, hM⟩
  have hbounds := abs_le.mp hM
  have hy_nonneg : (0 : R) ≤ z + (M : R) := by linarith
  have hex : ∃ n : ℕ, z + (M : R) < (n : R) := by
    refine ⟨2 * M + 1, ?_⟩
    push_cast
    linarith
  let m : ℕ := Nat.find hex
  have hm_lt : z + (M : R) < (m : R) := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hlt0 : z + (M : R) < 0 := by simpa [hm0] using hm_lt
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hj_le : (j : R) ≤ z + (M : R) := by
    have hnot : ¬ (z + (M : R) < (j : R)) := Nat.find_min hex (by omega : j < m)
    exact le_of_not_gt hnot
  have hj_lt : z + (M : R) < (j : R) + 1 := by
    have hm_cast : (m : R) = (j : R) + 1 := by rw [hj]; push_cast; rfl
    linarith
  let k : ℤ := (j : ℤ) - (M : ℤ)
  have hk_le : (k : R) ≤ z := by dsimp only [k]; push_cast; linarith
  have hk_lt : z < (k : R) + 1 := by dsimp only [k]; push_cast; linarith
  obtain ⟨u, _, hu_uniq⟩ := hZ z
  have hz_eq : z = u := hu_uniq z ⟨hz, le_rfl, lt_add_one z⟩
  have hk_eq : (k : R) = u := hu_uniq (k : R) ⟨intCast_mem Z k, hk_le, hk_lt⟩
  exact ⟨k, hz_eq.trans hk_eq.symm⟩

/-- Exact set-equality characterization `Z ∩ FinSubring R = range Int.cast`. -/
theorem mem_shepherdson_and_fin_iff {Z : Subring R} (hZ : IsShepherdsonIntegerPart Z) (z : R) :
    (z ∈ Z ∧ z ∈ FinSubring R) ↔ ∃ n : ℤ, z = (n : R) := by
  constructor
  · rintro ⟨hz, hfin⟩
    exact shepherdson_fin_eq_int_cast hZ hz hfin
  · rintro ⟨n, rfl⟩
    exact ⟨intCast_mem Z n, intCast_mem_finSubring n⟩

/-- Standard natural-number tetration `natTetration a 0 = 1`,
`natTetration a (h + 1) = a ^ (natTetration a h)`. -/
def natTetration (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => a ^ natTetration a h

/-- Iterated exponential tower inside an ordered exponential field `(R, E)` along logarithm `ℓ`:
`towerE E ℓ 0 = 1`, `towerE E ℓ (h + 1) = E (towerE E ℓ h * ℓ)`. -/
def towerE (E : R → R) (ℓ : R) : ℕ → R
  | 0 => 1
  | h + 1 => E (towerE E ℓ h * ℓ)

theorem exp_nat_mul {E : R → R} (hE0 : E 0 = 1) (hEadd : ∀ x y : R, E (x + y) = E x * E y)
    (x : R) : ∀ n : ℕ, E ((n : R) * x) = (E x) ^ n
  | 0 => by simp [hE0]
  | n + 1 => by
    push_cast
    rw [add_mul, one_mul, hEadd, exp_nat_mul hE0 hEadd x n, pow_succ]

theorem exp_neg {E : R → R} (hE0 : E 0 = 1) (hEadd : ∀ x y : R, E (x + y) = E x * E y)
    (x : R) : E (-x) = (E x)⁻¹ := by
  have hprod : E x * E (-x) = 1 := by rw [← hEadd, add_neg_cancel, hE0]
  have hne : E x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact zero_ne_one hprod
  exact eq_inv_of_mul_eq_one_right hprod

theorem exp_int_mul {E : R → R} (hE0 : E 0 = 1) (hEadd : ∀ x y : R, E (x + y) = E x * E y)
    (x : R) (k : ℤ) : E ((k : R) * x) = (E x) ^ k := by
  cases k with
  | ofNat n =>
    simpa [zpow_natCast] using exp_nat_mul hE0 hEadd x n
  | negSucc n =>
    have hcast : ((Int.negSucc n : ℤ) : R) * x = -(((n + 1 : ℕ) : R) * x) := by
      push_cast; ring
    rw [hcast, exp_neg hE0 hEadd, exp_nat_mul hE0 hEadd x (n + 1), zpow_negSucc]

theorem exp_pos_of_strictMono {E : R → R} (hE0 : E 0 = 1)
    (hEadd : ∀ x y : R, E (x + y) = E x * E y) (hEmono : StrictMono E) (x : R) : 0 < E x := by
  rcases le_total 0 x with hx | hx
  · have hge : E 0 ≤ E x := hEmono.monotone hx
    rw [hE0] at hge
    exact lt_of_lt_of_le zero_lt_one hge
  · have hneg : (0 : R) ≤ -x := by linarith
    have hEneg_pos : 0 < E (-x) := by
      have hge : E 0 ≤ E (-x) := hEmono.monotone hneg
      rw [hE0] at hge
      exact lt_of_lt_of_le zero_lt_one hge
    have hinv : E x = (E (-x))⁻¹ := by
      rw [exp_neg hE0 hEadd, inv_inv]
    rw [hinv]
    exact inv_pos.mpr hEneg_pos

theorem towerE_nat_eq {E : R → R} (hE0 : E 0 = 1) (hEadd : ∀ x y : R, E (x + y) = E x * E y)
    {a : ℕ} {ℓ : R} (hEℓ : E ℓ = (a : R)) :
    ∀ h : ℕ, towerE E ℓ h = (natTetration a h : R)
  | 0 => by simp [towerE, natTetration]
  | h + 1 => by
    simp only [towerE, natTetration, towerE_nat_eq hE0 hEadd hEℓ h]
    rw [exp_nat_mul hE0 hEadd, hEℓ]
    push_cast
    rfl

theorem towerE_pos {E : R → R} (hE0 : E 0 = 1) (hEadd : ∀ x y : R, E (x + y) = E x * E y)
    (hEmono : StrictMono E) (ℓ : R) : ∀ h : ℕ, 0 < towerE E ℓ h
  | 0 => by simp [towerE]
  | h + 1 => exp_pos_of_strictMono hE0 hEadd hEmono _

theorem towerE_strictMono_log {E : R → R} (hE0 : E 0 = 1)
    (hEadd : ∀ x y : R, E (x + y) = E x * E y) (hEmono : StrictMono E)
    {ℓ₁ ℓ₂ : R} (hℓ1_pos : 0 < ℓ₁) (hℓ_lt : ℓ₁ < ℓ₂) :
    ∀ h : ℕ, 1 ≤ h → towerE E ℓ₁ h < towerE E ℓ₂ h
  | 0, hh => absurd hh (by decide)
  | 1, _ => by
    simp only [towerE, one_mul]
    exact hEmono hℓ_lt
  | h + 2, _ => by
    have ih := towerE_strictMono_log hE0 hEadd hEmono hℓ1_pos hℓ_lt (h + 1) (Nat.succ_pos h)
    have hpos1 : 0 < towerE E ℓ₁ (h + 1) := towerE_pos hE0 hEadd hEmono ℓ₁ (h + 1)
    have hpos2 : 0 < towerE E ℓ₂ (h + 1) := lt_trans hpos1 ih
    simp only [towerE]
    apply hEmono
    calc towerE E ℓ₁ (h + 1) * ℓ₁
        < towerE E ℓ₁ (h + 1) * ℓ₂ := mul_lt_mul_of_pos_left hℓ_lt hpos1
      _ < towerE E ℓ₂ (h + 1) * ℓ₂ := mul_lt_mul_of_pos_right ih (lt_trans hℓ1_pos hℓ_lt)

/-- Direct bounded height-4 Shepherdson collapse: whenever `|towerE E ℓ 4| ≤ M` for some standard
`M : ℕ`, membership in `Z` is equivalent to equality with a standard integer `N : ℤ`. -/
theorem tower_bounded_shepherdson_iff_int_cast {Z : Subring R} (hZ : IsShepherdsonIntegerPart Z)
    {E : R → R} {ℓ : R} (hbd : ∃ M : ℕ, |towerE E ℓ 4| ≤ (M : R)) :
    towerE E ℓ 4 ∈ Z ↔ ∃ N : ℤ, towerE E ℓ 4 = (N : R) :=
  ⟨fun hmem => shepherdson_fin_eq_int_cast hZ hmem hbd,
   fun ⟨N, hN⟩ => hN ▸ intCast_mem Z N⟩

/-- **Algebraic Height-4 Shepherdson Collapse without Taylor Bounds (Corollary 2.2):**
In ANY strictly ordered field `R` with Shepherdson integer part `Z` and strictly increasing
exponential homomorphism `E : R → R`: if `3 < π_R < 4` with `E ℓ = π_R`, `E ℓ₃ = 3`, `E ℓ₄ = 4`,
then `natTetration 3 4 < towerE E ℓ 4 < natTetration 4 4` (standard integers!), and hence
`towerE E ℓ 4 ∈ Z ↔ ∃ N : ℤ, towerE E ℓ 4 = N`. -/
theorem tower_three_four_shepherdson_iff_int_cast {Z : Subring R} (hZ : IsShepherdsonIntegerPart Z)
    {E : R → R} (hE0 : E 0 = 1) (hEadd : ∀ x y : R, E (x + y) = E x * E y)
    (hEmono : StrictMono E) {πR ℓ ℓ₃ ℓ₄ : R}
    (h3 : 3 < πR) (h4 : πR < 4) (hEℓ : E ℓ = πR) (hE3 : E ℓ₃ = 3) (hE4 : E ℓ₄ = 4) :
    ((natTetration 3 4 : R) < towerE E ℓ 4 ∧ towerE E ℓ 4 < (natTetration 4 4 : R)) ∧
    (towerE E ℓ 4 ∈ Z ↔ ∃ N : ℤ, towerE E ℓ 4 = (N : R)) := by
  have hℓ3_pos : 0 < ℓ₃ := by
    have h13 : E 0 < E ℓ₃ := by rw [hE0, hE3]; norm_num
    exact hEmono.lt_iff_lt.mp h13
  have hℓ3_lt : ℓ₃ < ℓ := hEmono.lt_iff_lt.mp (by rw [hE3, hEℓ]; exact h3)
  have hℓ_lt4 : ℓ < ℓ₄ := hEmono.lt_iff_lt.mp (by rw [hEℓ, hE4]; exact h4)
  have hlow : (natTetration 3 4 : R) < towerE E ℓ 4 := by
    have h := towerE_strictMono_log hE0 hEadd hEmono hℓ3_pos hℓ3_lt 4 (by decide)
    rwa [towerE_nat_eq hE0 hEadd (by simpa using hE3 : E ℓ₃ = ((3 : ℕ) : R)) 4] at h
  have hhigh : towerE E ℓ 4 < (natTetration 4 4 : R) := by
    have h := towerE_strictMono_log hE0 hEadd hEmono (lt_trans hℓ3_pos hℓ3_lt) hℓ_lt4 4 (by decide)
    rwa [towerE_nat_eq hE0 hEadd (by simpa using hE4 : E ℓ₄ = ((4 : ℕ) : R)) 4] at h
  have hfin : towerE E ℓ 4 ∈ FinSubring R := by
    refine ⟨natTetration 4 4, ?_⟩
    rw [abs_of_pos (towerE_pos hE0 hEadd hEmono ℓ 4)]
    exact hhigh.le
  exact ⟨⟨hlow, hhigh⟩, tower_bounded_shepherdson_iff_int_cast hZ hfin⟩

end FinSubringAndShepherdson

/-! ## Section 2: Canonical Standard-Part Ring Homomorphism `standardPart : FinSubring R →+* ℝ` -/

section StandardPartConstruction

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private def lowerRatSet (x : FinSubring R) : Set ℝ :=
  {q : ℝ | ∃ r : ℚ, (r : ℝ) = q ∧ (r : R) ≤ x.1}

private theorem lowerRatSet_nonempty (x : FinSubring R) : (lowerRatSet x).Nonempty := by
  rcases x.2 with ⟨M, hM⟩
  refine ⟨(-(M : ℚ) : ℝ), -(M : ℚ), rfl, ?_⟩
  have h := (abs_le.mp hM).1
  simpa using h

private theorem lowerRatSet_bddAbove (x : FinSubring R) : BddAbove (lowerRatSet x) := by
  rcases x.2 with ⟨M, hM⟩
  refine ⟨(M : ℝ), ?_⟩
  rintro q ⟨r, rfl, hr⟩
  have hrM : (r : R) ≤ ((M : ℚ) : R) := by
    simpa using le_trans hr (abs_le.mp hM).2
  have hrM_Q : r ≤ (M : ℚ) := Rat.cast_le.mp hrM
  exact_mod_cast hrM_Q

/-- Canonical standard-part map `stVal : FinSubring R → ℝ` defined as the Dedekind supremum of
all rationals `r ≤ x` in `R`. -/
noncomputable def stVal (x : FinSubring R) : ℝ :=
  sSup (lowerRatSet x)

theorem rat_le_stVal {x : FinSubring R} {r : ℚ} (h : (r : R) ≤ x.1) :
    (r : ℝ) ≤ stVal x :=
  le_csSup (lowerRatSet_bddAbove x) ⟨r, rfl, h⟩

theorem stVal_le_rat {x : FinSubring R} {r : ℚ} (h : x.1 ≤ (r : R)) :
    stVal x ≤ (r : ℝ) := by
  refine csSup_le (lowerRatSet_nonempty x) ?_
  rintro q ⟨s, rfl, hs⟩
  have hsr : (s : R) ≤ (r : R) := le_trans hs h
  exact_mod_cast (Rat.cast_le.mp hsr)

theorem rat_lt_of_lt_stVal {x : FinSubring R} {r : ℚ} (h : (r : ℝ) < stVal x) :
    (r : R) < x.1 := by
  by_contra hle
  push Not at hle
  exact not_le_of_gt h (stVal_le_rat hle)

theorem lt_rat_of_stVal_lt {x : FinSubring R} {r : ℚ} (h : stVal x < (r : ℝ)) :
    x.1 < (r : R) := by
  by_contra hle
  push Not at hle
  exact not_le_of_gt h (rat_le_stVal hle)

theorem stVal_mono {x y : FinSubring R} (h : x.1 ≤ y.1) : stVal x ≤ stVal y := by
  refine csSup_le (lowerRatSet_nonempty x) ?_
  rintro q ⟨r, rfl, hr⟩
  exact rat_le_stVal (le_trans hr h)

theorem stVal_ratCast (q : ℚ) :
    stVal ⟨(q : R), ratCast_mem_finSubring q⟩ = (q : ℝ) :=
  le_antisymm (stVal_le_rat le_rfl) (rat_le_stVal le_rfl)

theorem stVal_approx (x : FinSubring R) {q : ℚ} (hq : 0 < q) :
    ∃ r : ℚ, |x.1 - (r : R)| ≤ (q : R) ∧ |stVal x - (r : ℝ)| ≤ (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show stVal x - (q : ℝ) < stVal x by linarith)
  have hr_lt_x : (r : R) < x.1 := rat_lt_of_lt_stVal hr2
  have hx_lt_rq : x.1 < ((r + q : ℚ) : R) := by
    apply lt_rat_of_stVal_lt
    push_cast
    linarith
  refine ⟨r, ?_, ?_⟩
  · rw [abs_le]
    have hq_nonneg : (0 : R) ≤ (q : R) := Rat.cast_nonneg.mpr hq.le
    push_cast at hx_lt_rq
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

theorem stVal_add (x y : FinSubring R) : stVal (x + y) = stVal x + stVal y := by
  by_contra hne
  have hpos : 0 < |stVal (x + y) - (stVal x + stVal y)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (show (0 : ℝ) < |stVal (x + y) - (stVal x + stVal y)| / 5 by linarith)
  have hq_posQ : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos
  obtain ⟨rx, hrxR, hrx⟩ := stVal_approx x hq_posQ
  obtain ⟨ry, hryR, hry⟩ := stVal_approx y hq_posQ
  have hxyR : |(x + y).1 - ((rx + ry : ℚ) : R)| ≤ ((2 * q : ℚ) : R) := by
    have hsub : (x + y).1 - ((rx + ry : ℚ) : R) = (x.1 - (rx : R)) + (y.1 - (ry : R)) := by
      change (x.1 + y.1) - ((rx + ry : ℚ) : R) = _
      push_cast; ring
    rw [hsub]
    have h1 := abs_add_le (x.1 - (rx : R)) (y.1 - (ry : R))
    push_cast
    linarith
  have hxy_lo : ((rx + ry - 2 * q : ℚ) : R) ≤ (x + y).1 := by
    have h := (abs_le.mp hxyR).1
    push_cast at h ⊢; linarith
  have hxy_hi : (x + y).1 ≤ ((rx + ry + 2 * q : ℚ) : R) := by
    have h := (abs_le.mp hxyR).2
    push_cast at h ⊢; linarith
  have hst_lo : ((rx + ry - 2 * q : ℚ) : ℝ) ≤ stVal (x + y) := rat_le_stVal hxy_lo
  have hst_hi : stVal (x + y) ≤ ((rx + ry + 2 * q : ℚ) : ℝ) := stVal_le_rat hxy_hi
  have hdiff : |stVal (x + y) - (stVal x + stVal y)| ≤ 4 * (q : ℝ) := by
    have hrx' := abs_le.mp hrx
    have hry' := abs_le.mp hry
    push_cast at hst_lo hst_hi
    rw [abs_le]
    constructor <;> linarith
  linarith

theorem stVal_mul (x y : FinSubring R) : stVal (x * y) = stVal x * stVal y := by
  by_contra hne
  have hpos : 0 < |stVal (x * y) - stVal x * stVal y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases x.2 with ⟨Mx, hMx⟩
  rcases y.2 with ⟨My, hMy⟩
  let M : ℕ := max Mx My + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxM : |x.1| ≤ (M : R) := le_trans hMx (by exact_mod_cast (show Mx ≤ M by omega))
  have hyM : |y.1| ≤ (M : R) := le_trans hMy (by exact_mod_cast (show My ≤ M by omega))
  have hstyM : |stVal y| ≤ (M : ℝ) := by
    have h1 := abs_le.mp hyM
    rw [abs_le]
    constructor
    · have hlo : ((-(M : ℚ) : ℚ) : R) ≤ y.1 := by simpa using h1.1
      simpa using rat_le_stVal hlo
    · have hhi : y.1 ≤ ((M : ℚ) : R) := by simpa using h1.2
      simpa using stVal_le_rat hhi
  let K : ℝ := 2 * (M : ℝ) + 1
  have hK_pos : 0 < K := by dsimp only [K]; linarith
  let bound : ℝ := min 1 (|stVal (x * y) - stVal x * stVal y| / (3 * K))
  have hbd_pos : 0 < bound := lt_min zero_lt_one (div_pos hpos (by linarith))
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hbd_pos
  have hq_posQ : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos
  have hq_le1 : (q : ℝ) ≤ 1 := le_trans hq_lt.le (min_le_left _ _)
  have hq_le1R : (q : R) ≤ 1 := by exact_mod_cast (show q ≤ 1 by exact_mod_cast hq_le1)
  obtain ⟨rx, hrxR, hrx⟩ := stVal_approx x hq_posQ
  obtain ⟨ry, hryR, hry⟩ := stVal_approx y hq_posQ
  have hrx_bdR : |(rx : R)| ≤ ((M + 1 : ℕ) : R) := by
    have h1 := abs_le.mp hxM
    have h2 := abs_le.mp hrxR
    rw [abs_le]; push_cast; constructor <;> linarith
  have hrx_bd : |(rx : ℝ)| ≤ (M : ℝ) + 1 := by
    have h1 := abs_le.mp hrx_bdR
    have hQ1 : -((M + 1 : ℕ) : ℚ) ≤ rx := by
      refine (Rat.cast_le (K := R)).mp ?_
      simpa only [Rat.cast_neg, Rat.cast_natCast] using h1.1
    have hQ2 : rx ≤ ((M + 1 : ℕ) : ℚ) := by
      refine (Rat.cast_le (K := R)).mp ?_
      simpa only [Rat.cast_natCast] using h1.2
    rw [abs_le]
    have hR1 : -(((M + 1 : ℕ) : ℚ) : ℝ) ≤ (rx : ℝ) := by
      simpa only [Rat.cast_neg] using (Rat.cast_le (K := ℝ)).mpr hQ1
    have hR2 : (rx : ℝ) ≤ (((M + 1 : ℕ) : ℚ) : ℝ) := (Rat.cast_le (K := ℝ)).mpr hQ2
    push_cast at hR1 hR2
    exact ⟨hR1, hR2⟩
  let cQ : ℚ := ((2 * M + 1 : ℕ) : ℚ) * q
  have hxyR : |(x * y).1 - ((rx * ry : ℚ) : R)| ≤ (cQ : R) := by
    have hdecomp : (x * y).1 - ((rx * ry : ℚ) : R) =
        (x.1 - (rx : R)) * y.1 + (rx : R) * (y.1 - (ry : R)) := by
      change x.1 * y.1 - ((rx * ry : ℚ) : R) = _
      push_cast; ring
    rw [hdecomp]
    have htri := abs_add_le ((x.1 - (rx : R)) * y.1) ((rx : R) * (y.1 - (ry : R)))
    rw [abs_mul, abs_mul] at htri
    have h1 : |x.1 - (rx : R)| * |y.1| ≤ (q : R) * (M : R) :=
      mul_le_mul hrxR hyM (abs_nonneg _) (Rat.cast_nonneg.mpr hq_posQ.le)
    have h2 : |(rx : R)| * |y.1 - (ry : R)| ≤ ((M + 1 : ℕ) : R) * (q : R) :=
      mul_le_mul hrx_bdR hryR (abs_nonneg _) (Nat.cast_nonneg _)
    dsimp only [cQ]
    push_cast at h2 ⊢
    linarith
  have hst_xy : |stVal (x * y) - (rx : ℝ) * (ry : ℝ)| ≤ (cQ : ℝ) := by
    have hlo : ((rx * ry - cQ : ℚ) : R) ≤ (x * y).1 := by
      have h := (abs_le.mp hxyR).1; push_cast at h ⊢; linarith
    have hhi : (x * y).1 ≤ ((rx * ry + cQ : ℚ) : R) := by
      have h := (abs_le.mp hxyR).2; push_cast at h ⊢; linarith
    have h1 := rat_le_stVal hlo
    have h2 := stVal_le_rat hhi
    push_cast at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hst_prod : |stVal x * stVal y - (rx : ℝ) * (ry : ℝ)| ≤ (cQ : ℝ) := by
    have hdecomp : stVal x * stVal y - (rx : ℝ) * (ry : ℝ) =
        (stVal x - (rx : ℝ)) * stVal y + (rx : ℝ) * (stVal y - (ry : ℝ)) := by ring
    rw [hdecomp]
    have htri := abs_add_le ((stVal x - (rx : ℝ)) * stVal y) ((rx : ℝ) * (stVal y - (ry : ℝ)))
    rw [abs_mul, abs_mul] at htri
    have h1 : |stVal x - (rx : ℝ)| * |stVal y| ≤ (q : ℝ) * (M : ℝ) :=
      mul_le_mul hrx hstyM (abs_nonneg _) hq_pos.le
    have h2 : |(rx : ℝ)| * |stVal y - (ry : ℝ)| ≤ ((M : ℝ) + 1) * (q : ℝ) :=
      mul_le_mul hrx_bd hry (abs_nonneg _) (by linarith)
    dsimp only [cQ]
    push_cast
    linarith
  have hdiff : |stVal (x * y) - stVal x * stVal y| ≤ 2 * (cQ : ℝ) := by
    have hsub : stVal (x * y) - stVal x * stVal y =
        (stVal (x * y) - (rx : ℝ) * (ry : ℝ)) - (stVal x * stVal y - (rx : ℝ) * (ry : ℝ)) := by ring
    rw [hsub]
    have h1 := abs_sub (stVal (x * y) - (rx : ℝ) * (ry : ℝ)) (stVal x * stVal y - (rx : ℝ) * (ry : ℝ))
    linarith
  have hcQ_eq : (cQ : ℝ) = K * (q : ℝ) := by dsimp only [cQ, K]; push_cast; ring
  have hq_lt2 : (q : ℝ) < |stVal (x * y) - stVal x * stVal y| / (3 * K) :=
    lt_of_lt_of_le hq_lt (min_le_right _ _)
  have h3Kq : 3 * K * (q : ℝ) < |stVal (x * y) - stVal x * stVal y| :=
    (lt_div_iff₀ (by linarith : 0 < 3 * K)).mp hq_lt2 |> fun h => by linarith
  rw [hcQ_eq] at hdiff
  linarith

/-- The canonical order-preserving standard-part ring homomorphism `standardPart : FinSubring R →+* ℝ`. -/
noncomputable def standardPart (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    FinSubring R →+* ℝ where
  toFun := stVal
  map_one' := by
    have h : (1 : FinSubring R) = ⟨((1 : ℚ) : R), ratCast_mem_finSubring 1⟩ := by
      apply Subtype.ext; simp
    rw [h, stVal_ratCast]; simp
  map_mul' := stVal_mul
  map_zero' := by
    have h : (0 : FinSubring R) = ⟨((0 : ℚ) : R), ratCast_mem_finSubring 0⟩ := by
      apply Subtype.ext; simp
    rw [h, stVal_ratCast]; simp
  map_add' := stVal_add

theorem standardPart_apply (x : FinSubring R) : standardPart R x = stVal x := rfl

theorem standardPart_mono {x y : FinSubring R} (h : x.1 ≤ y.1) :
    standardPart R x ≤ standardPart R y := stVal_mono h

theorem standardPart_ratCast (q : ℚ) :
    standardPart R ⟨(q : R), ratCast_mem_finSubring q⟩ = (q : ℝ) := stVal_ratCast q

theorem standardPart_intCast (n : ℤ) :
    standardPart R ⟨(n : R), intCast_mem_finSubring n⟩ = (n : ℝ) := by
  have h : (⟨(n : R), intCast_mem_finSubring n⟩ : FinSubring R) =
      ⟨((n : ℚ) : R), ratCast_mem_finSubring (n : ℚ)⟩ := by
    apply Subtype.ext; simp
  rw [h, standardPart_ratCast]; simp

/-- Rational-cut characterization: if `x : FinSubring R` satisfies the same rational Dedekind
enclosures as `α : ℝ`, then `standardPart R x = α`. -/
theorem standardPart_eq_of_rat_enclosure (x : FinSubring R) (α : ℝ)
    (hlo : ∀ r : ℚ, (r : ℝ) < α → (r : R) ≤ x.1)
    (hhi : ∀ r : ℚ, α < (r : ℝ) → x.1 ≤ (r : R)) :
    standardPart R x = α := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hgt
    have hle : standardPart R x ≤ (r : ℝ) := stVal_le_rat (hhi r hr1)
    linarith
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    have hge : (r : ℝ) ≤ standardPart R x := rat_le_stVal (hlo r hr2)
    linarith

end StandardPartConstruction

/-! ## Section 3: Abstract & Unconditional Standard-Part Barrier Collapse (Lemma 3.1) -/

section StandardPartForcing

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- **Abstract Standard-Part Barrier Collapse Theorem:**
For any subring `B ≤ R` closed under `E : R → R` and any ring homomorphism `st : B →+* ℝ`
intertwining `E` with `Real.exp` (`st ⟨E x, _⟩ = Real.exp (st x)`): if `πR, ℓ ∈ B`,
`E ℓ = πR`, `0 < st ⟨πR, _⟩`, and `towerE E ℓ 4 = N` (`N : ℤ`), then
`tetration (st ⟨πR, _⟩) 4 = N` in `ℝ`. In particular:
- whenever `3 < st ⟨πR, _⟩ < 4`, `st ⟨πR, _⟩` is the unique fourth super-root `t_N` in `(3, 4)`;
- whenever `st ⟨πR, _⟩ = Real.pi`, `tetration Real.pi 4 = N` in actual `ℝ`! -/
theorem ordered_barrier_standard_part_collapse
    (B : Subring R) (st : B →+* ℝ) (E : R → R)
    (hBE : ∀ x : B, E x.1 ∈ B)
    (hstE : ∀ x : B, st ⟨E x.1, hBE x⟩ = Real.exp (st x))
    {πR ℓ : R} (hπB : πR ∈ B) (hℓB : ℓ ∈ B) (hEℓ : E ℓ = πR)
    (hπ_pos : 0 < st ⟨πR, hπB⟩)
    {N : ℤ} (htet4 : towerE E ℓ 4 = (N : R)) :
    PiTower.FrozenRound4.tetration (st ⟨πR, hπB⟩) 4 = (N : ℝ) ∧
    (3 < st ⟨πR, hπB⟩ → st ⟨πR, hπB⟩ < 4 →
      ∀ t : ℝ, 3 < t → t < 4 → PiTower.FrozenRound4.tetration t 4 = (N : ℝ) →
        st ⟨πR, hπB⟩ = t) ∧
    (st ⟨πR, hπB⟩ = Real.pi → PiTower.FrozenRound4.tetration Real.pi 4 = (N : ℝ)) := by
  have hstℓ : st ⟨ℓ, hℓB⟩ = Real.log (st ⟨πR, hπB⟩) := by
    have h1 : Real.exp (st ⟨ℓ, hℓB⟩) = st ⟨πR, hπB⟩ := by
      have h2 := hstE ⟨ℓ, hℓB⟩
      have heq : (⟨E ℓ, hBE ⟨ℓ, hℓB⟩⟩ : B) = ⟨πR, hπB⟩ := Subtype.ext hEℓ
      rw [heq] at h2
      exact h2.symm
    rw [← h1, Real.log_exp]
  have hmem : ∀ h : ℕ, towerE E ℓ h ∈ B := by
    intro h
    induction h with
    | zero => exact B.one_mem
    | succ h ih => exact hBE ⟨towerE E ℓ h * ℓ, B.mul_mem ih hℓB⟩
  have hstep : ∀ h : ℕ,
      st ⟨towerE E ℓ h, hmem h⟩ = PiTower.FrozenRound4.tetration (st ⟨πR, hπB⟩) h := by
    intro h
    induction h with
    | zero =>
      have h1 : (⟨towerE E ℓ 0, hmem 0⟩ : B) = 1 := rfl
      rw [h1, map_one]
      rfl
    | succ h ih =>
      have h2 := hstE ⟨towerE E ℓ h * ℓ, B.mul_mem (hmem h) hℓB⟩
      have hmul : st ⟨towerE E ℓ h * ℓ, B.mul_mem (hmem h) hℓB⟩ =
          st ⟨towerE E ℓ h, hmem h⟩ * st ⟨ℓ, hℓB⟩ :=
        map_mul st ⟨towerE E ℓ h, hmem h⟩ ⟨ℓ, hℓB⟩
      calc st ⟨towerE E ℓ (h + 1), hmem (h + 1)⟩
          = Real.exp (st ⟨towerE E ℓ h * ℓ, B.mul_mem (hmem h) hℓB⟩) := h2
        _ = Real.exp (PiTower.FrozenRound4.tetration (st ⟨πR, hπB⟩) h * Real.log (st ⟨πR, hπB⟩)) := by
            rw [hmul, ih, hstℓ]
        _ = PiTower.FrozenRound4.tetration (st ⟨πR, hπB⟩) (h + 1) := by
            simp only [PiTower.FrozenRound4.tetration]
            rw [Real.rpow_def_of_pos hπ_pos, mul_comm]
  have htet_eq : PiTower.FrozenRound4.tetration (st ⟨πR, hπB⟩) 4 = (N : ℝ) := by
    rw [← hstep 4]
    have hN : (⟨towerE E ℓ 4, hmem 4⟩ : B) = (N : B) := by
      apply Subtype.ext
      simpa using htet4
    rw [hN, map_intCast]
  refine ⟨htet_eq, ?_, ?_⟩
  · intro h3 h4 t ht3 ht4 ht_eq
    exact PiTower.RealSuperRootBarrier.tetration_four_strictMonoOn_three_four.injOn
      ⟨h3.le, h4.le⟩ ⟨ht3.le, ht4.le⟩ (htet_eq.trans ht_eq.symm)
  · intro hpi
    rwa [hpi] at htet_eq

/-- Key squeezing identity behind Lemma 3.1: for ANY strictly increasing exponential homomorphism
`E : R → R` with `E ℓ = ϖ`, `1 < standardPart R ϖ`, and any `u ∈ FinSubring R`,
`E (u * ℓ) ∈ FinSubring R` and `standardPart R (E (u * ℓ)) = (standardPart R ϖ) ^ (standardPart R u)`. -/
theorem standardPart_exp_mul_log {E : R → R} (hE0 : E 0 = 1)
    (hEadd : ∀ x y : R, E (x + y) = E x * E y) (hEmono : StrictMono E)
    {ϖ ℓ : R} (hϖ_fin : ϖ ∈ FinSubring R) (hEℓ : E ℓ = ϖ)
    (hϖ_gt1 : 1 < standardPart R ⟨ϖ, hϖ_fin⟩) (u : FinSubring R) :
    ∃ hEu : E (u.1 * ℓ) ∈ FinSubring R,
      standardPart R ⟨E (u.1 * ℓ), hEu⟩ =
        (standardPart R ⟨ϖ, hϖ_fin⟩) ^ (standardPart R u) := by
  have hϖ_gt1R : (1 : R) < ϖ := by
    have h1 : ((1 : ℚ) : ℝ) < stVal ⟨ϖ, hϖ_fin⟩ := by
      rw [Rat.cast_one]
      exact hϖ_gt1
    simpa using rat_lt_of_lt_stVal h1
  have hℓ_pos : 0 < ℓ := hEmono.lt_iff_lt.mp (by rw [hE0, hEℓ]; exact hϖ_gt1R)
  have hEu_pos : 0 < E (u.1 * ℓ) := exp_pos_of_strictMono hE0 hEadd hEmono _
  -- Bound `E (u * ℓ)` above by `ϖ ^ M ∈ FinSubring R` so `E (u * ℓ) ∈ FinSubring R`.
  have hEu_fin : E (u.1 * ℓ) ∈ FinSubring R := by
    rcases u.2 with ⟨M, hM⟩
    have hu_le : u.1 ≤ (M : R) := (abs_le.mp hM).2
    have hle : E (u.1 * ℓ) ≤ ϖ ^ M := by
      rw [← hEℓ, ← exp_nat_mul hE0 hEadd]
      exact hEmono.monotone (mul_le_mul_of_nonneg_right hu_le hℓ_pos.le)
    rcases ((FinSubring R).pow_mem hϖ_fin M) with ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rw [abs_of_pos hEu_pos]
    exact le_trans hle (le_trans (le_abs_self _) hB)
  refine ⟨hEu_fin, ?_⟩
  let T : ℝ := standardPart R ⟨ϖ, hϖ_fin⟩
  let y : ℝ := standardPart R ⟨E (u.1 * ℓ), hEu_fin⟩
  have hT_pos : 0 < T := lt_trans zero_lt_one hϖ_gt1
  have hy_nonneg : 0 ≤ y := by
    have h0 := standardPart_mono (x := (0 : FinSubring R)) (y := ⟨E (u.1 * ℓ), hEu_fin⟩) hEu_pos.le
    rw [map_zero] at h0
    exact h0
  -- Rational lower bound: for every `r : ℚ` with `(r : ℝ) < standardPart R u`, `T ^ (r : ℝ) ≤ y`.
  have hlow_rat : ∀ r : ℚ, (r : ℝ) < standardPart R u → T ^ (r : ℝ) ≤ y := by
    intro r hr_lt
    have hr_ltR : (r : R) < u.1 := rat_lt_of_lt_stVal hr_lt
    have hq_pos : 0 < r.den := r.pos
    have hq_posR : (0 : R) < (r.den : R) := Nat.cast_pos.mpr hq_pos
    have hnum_lt : (r.num : R) < (r.den : R) * u.1 := by
      have hmul := mul_lt_mul_of_pos_left hr_ltR hq_posR
      have hrat : (r.den : R) * (r : R) = (r.num : R) := by
        have hQ : (r.den : ℚ) * r = (r.num : ℚ) := by
          have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
          conv_lhs => rhs; rw [← Rat.num_div_den r]
          field_simp [hden]
        exact_mod_cast hQ
      rwa [hrat] at hmul
    have hE_lt : ϖ ^ r.num < (E (u.1 * ℓ)) ^ r.den := by
      rw [← hEℓ, ← exp_int_mul hE0 hEadd, ← exp_nat_mul hE0 hEadd]
      apply hEmono
      have hmul := mul_lt_mul_of_pos_right hnum_lt hℓ_pos
      simpa [mul_assoc] using hmul
    -- Clear possible negative `r.num` before taking `standardPart`.
    have hpow_le : T ^ r.num ≤ y ^ r.den := by
      cases hn : r.num with
      | ofNat k =>
        rw [hn] at hE_lt
        rw [Int.ofNat_eq_natCast, zpow_natCast] at hE_lt ⊢
        have hst := standardPart_mono
          (x := (⟨ϖ, hϖ_fin⟩ : FinSubring R) ^ k)
          (y := (⟨E (u.1 * ℓ), hEu_fin⟩ : FinSubring R) ^ r.den)
          (by simpa using hE_lt.le)
        rw [map_pow, map_pow] at hst
        exact hst
      | negSucc k =>
        rw [hn] at hE_lt
        rw [zpow_negSucc] at hE_lt ⊢
        have hϖ_posR : 0 < ϖ := lt_trans zero_lt_one hϖ_gt1R
        have hmul_R : (1 : R) ≤ ϖ ^ (k + 1) * (E (u.1 * ℓ)) ^ r.den := by
          have hpos_pow : 0 < ϖ ^ (k + 1) := pow_pos hϖ_posR (k + 1)
          have h1 := mul_le_mul_of_nonneg_left hE_lt.le hpos_pow.le
          rwa [mul_inv_cancel₀ hpos_pow.ne'] at h1
        have hst := standardPart_mono
          (x := (1 : FinSubring R))
          (y := (⟨ϖ, hϖ_fin⟩ : FinSubring R) ^ (k + 1) *
            (⟨E (u.1 * ℓ), hEu_fin⟩ : FinSubring R) ^ r.den)
          (by simpa using hmul_R)
        simp only [map_one, map_mul, map_pow] at hst
        have hTpow_pos : 0 < T ^ (k + 1) := pow_pos hT_pos (k + 1)
        exact (inv_le_iff_one_le_mul₀ hTpow_pos).mpr (by simpa [T, y, mul_comm] using hst)
    have hr_cast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      rw [Rat.cast_def]
    have hpow_rpow : (T ^ (r : ℝ)) ^ r.den = T ^ r.num := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le, hr_cast,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq_pos.ne'), Real.rpow_intCast]
    rw [← hpow_rpow] at hpow_le
    exact le_of_pow_le_pow_left₀ hq_pos.ne' hy_nonneg hpow_le
  -- Rational upper bound: for every `r : ℚ` with `standardPart R u < (r : ℝ)`, `y ≤ T ^ (r : ℝ)`.
  have hhigh_rat : ∀ r : ℚ, standardPart R u < (r : ℝ) → y ≤ T ^ (r : ℝ) := by
    intro r hr_gt
    have hr_gtR : u.1 < (r : R) := lt_rat_of_stVal_lt hr_gt
    have hq_pos : 0 < r.den := r.pos
    have hq_posR : (0 : R) < (r.den : R) := Nat.cast_pos.mpr hq_pos
    have hnum_gt : (r.den : R) * u.1 < (r.num : R) := by
      have hmul := mul_lt_mul_of_pos_left hr_gtR hq_posR
      have hrat : (r.den : R) * (r : R) = (r.num : R) := by
        have hQ : (r.den : ℚ) * r = (r.num : ℚ) := by
          have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
          conv_lhs => rhs; rw [← Rat.num_div_den r]
          field_simp [hden]
        exact_mod_cast hQ
      rwa [hrat] at hmul
    have hE_gt : (E (u.1 * ℓ)) ^ r.den < ϖ ^ r.num := by
      rw [← hEℓ, ← exp_int_mul hE0 hEadd, ← exp_nat_mul hE0 hEadd]
      apply hEmono
      have hmul := mul_lt_mul_of_pos_right hnum_gt hℓ_pos
      simpa [mul_assoc] using hmul
    have hpow_le : y ^ r.den ≤ T ^ r.num := by
      cases hn : r.num with
      | ofNat k =>
        rw [hn] at hE_gt
        rw [Int.ofNat_eq_natCast, zpow_natCast] at hE_gt ⊢
        have hst := standardPart_mono
          (x := (⟨E (u.1 * ℓ), hEu_fin⟩ : FinSubring R) ^ r.den)
          (y := (⟨ϖ, hϖ_fin⟩ : FinSubring R) ^ k)
          (by simpa using hE_gt.le)
        rw [map_pow, map_pow] at hst
        exact hst
      | negSucc k =>
        rw [hn] at hE_gt
        rw [zpow_negSucc] at hE_gt ⊢
        have hϖ_posR : 0 < ϖ := lt_trans zero_lt_one hϖ_gt1R
        have hmul_R : ϖ ^ (k + 1) * (E (u.1 * ℓ)) ^ r.den ≤ (1 : R) := by
          have hpos_pow : 0 < ϖ ^ (k + 1) := pow_pos hϖ_posR (k + 1)
          have h1 := mul_le_mul_of_nonneg_left hE_gt.le hpos_pow.le
          rwa [mul_inv_cancel₀ hpos_pow.ne'] at h1
        have hst := standardPart_mono
          (x := (⟨ϖ, hϖ_fin⟩ : FinSubring R) ^ (k + 1) *
            (⟨E (u.1 * ℓ), hEu_fin⟩ : FinSubring R) ^ r.den)
          (y := (1 : FinSubring R))
          (by simpa using hmul_R)
        simp only [map_one, map_mul, map_pow] at hst
        have hTpow_pos : 0 < T ^ (k + 1) := pow_pos hT_pos (k + 1)
        rw [← one_div, le_div_iff₀ hTpow_pos]
        simpa [T, y, mul_comm] using hst
    have hr_cast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by rw [Rat.cast_def]
    have hpow_rpow : (T ^ (r : ℝ)) ^ r.den = T ^ r.num := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le, hr_cast,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq_pos.ne'), Real.rpow_intCast]
    rw [← hpow_rpow] at hpow_le
    exact le_of_pow_le_pow_left₀ hq_pos.ne' (Real.rpow_pos_of_pos hT_pos _).le hpow_le
  -- Squeeze `y = T ^ (standardPart R u)` using continuity / logarithm monotonicity.
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hy_pos : 0 < y := lt_trans (Real.rpow_pos_of_pos hT_pos _) hgt
    have hlogT_pos : 0 < Real.log T := Real.log_pos hϖ_gt1
    have hlt_exp : standardPart R u < Real.log y / Real.log T := by
      rw [lt_div_iff₀ hlogT_pos]
      have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hT_pos _) hgt
      rw [Real.log_rpow hT_pos] at hlog
      exact hlog
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt_exp
    have hy_le : y ≤ T ^ (r : ℝ) := hhigh_rat r hr1
    have hr_lt_y : T ^ (r : ℝ) < y := by
      rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_log hy_pos]
      apply Real.exp_lt_exp.mpr
      have := (lt_div_iff₀ hlogT_pos).mp hr2
      linarith
    linarith
  · by_contra hlt
    push Not at hlt
    have hlogT_pos : 0 < Real.log T := Real.log_pos hϖ_gt1
    by_cases hy0 : y = 0
    · obtain ⟨r, hr1, _⟩ := exists_rat_btwn (show standardPart R u - 1 < standardPart R u by linarith)
      have hpos_r : 0 < T ^ (r : ℝ) := Real.rpow_pos_of_pos hT_pos _
      have hle := hlow_rat r (by linarith)
      linarith
    · have hy_pos : 0 < y := lt_of_le_of_ne hy_nonneg (Ne.symm hy0)
      have hlt_exp : Real.log y / Real.log T < standardPart R u := by
        rw [div_lt_iff₀ hlogT_pos]
        have hlog := Real.log_lt_log hy_pos hlt
        rw [Real.log_rpow hT_pos] at hlog
        exact hlog
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt_exp
      have hy_ge : T ^ (r : ℝ) ≤ y := hlow_rat r hr2
      have hr_gt_y : y < T ^ (r : ℝ) := by
        rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_log hy_pos]
        apply Real.exp_lt_exp.mpr
        have := (div_lt_iff₀ hlogT_pos).mp hr1
        linarith
      linarith

/-- **Unconditional Standard-Part Forcing (Lemma 3.1):**
In ANY strictly ordered field `R` with a strictly increasing exponential homomorphism `E : R → R`
(zero Taylor bounds, zero `Archimedean`, zero `st (E x) = exp (st x)` hypothesis!):
if `ϖ ∈ FinSubring R`, `1 < standardPart R ϖ`, `E ℓ = ϖ`, and `towerE E ℓ 4 = N` (`N : ℤ`),
then `tetration (standardPart R ϖ) 4 = N` in `ℝ`! -/
theorem standard_part_forcing_of_monotone_exp {E : R → R} (hE0 : E 0 = 1)
    (hEadd : ∀ x y : R, E (x + y) = E x * E y) (hEmono : StrictMono E)
    {ϖ ℓ : R} (hϖ_fin : ϖ ∈ FinSubring R) (hEℓ : E ℓ = ϖ)
    (hϖ_gt1 : 1 < standardPart R ⟨ϖ, hϖ_fin⟩)
    {N : ℤ} (htet4 : towerE E ℓ 4 = (N : R)) :
    PiTower.FrozenRound4.tetration (standardPart R ⟨ϖ, hϖ_fin⟩) 4 = (N : ℝ) := by
  let T : ℝ := standardPart R ⟨ϖ, hϖ_fin⟩
  have h1 : towerE E ℓ 1 = ϖ := by simp [towerE, hEℓ]
  have hw1_fin : towerE E ℓ 1 ∈ FinSubring R := h1 ▸ hϖ_fin
  have hw1_st : standardPart R ⟨towerE E ℓ 1, hw1_fin⟩ = T := by
    have heq : (⟨towerE E ℓ 1, hw1_fin⟩ : FinSubring R) = ⟨ϖ, hϖ_fin⟩ := Subtype.ext h1
    rw [heq]
  obtain ⟨hw2_fin, hw2_st⟩ :=
    standardPart_exp_mul_log hE0 hEadd hEmono hϖ_fin hEℓ hϖ_gt1 ⟨towerE E ℓ 1, hw1_fin⟩
  change towerE E ℓ 2 ∈ FinSubring R at hw2_fin
  change standardPart R ⟨towerE E ℓ 2, hw2_fin⟩ = T ^ standardPart R ⟨towerE E ℓ 1, hw1_fin⟩ at hw2_st
  rw [hw1_st] at hw2_st
  obtain ⟨hw3_fin, hw3_st⟩ :=
    standardPart_exp_mul_log hE0 hEadd hEmono hϖ_fin hEℓ hϖ_gt1 ⟨towerE E ℓ 2, hw2_fin⟩
  change towerE E ℓ 3 ∈ FinSubring R at hw3_fin
  change standardPart R ⟨towerE E ℓ 3, hw3_fin⟩ = T ^ standardPart R ⟨towerE E ℓ 2, hw2_fin⟩ at hw3_st
  rw [hw2_st] at hw3_st
  obtain ⟨hw4_fin, hw4_st⟩ :=
    standardPart_exp_mul_log hE0 hEadd hEmono hϖ_fin hEℓ hϖ_gt1 ⟨towerE E ℓ 3, hw3_fin⟩
  change towerE E ℓ 4 ∈ FinSubring R at hw4_fin
  change standardPart R ⟨towerE E ℓ 4, hw4_fin⟩ = T ^ standardPart R ⟨towerE E ℓ 3, hw3_fin⟩ at hw4_st
  rw [hw3_st] at hw4_st
  have h4N : standardPart R ⟨towerE E ℓ 4, hw4_fin⟩ = (N : ℝ) := by
    have heq : (⟨towerE E ℓ 4, hw4_fin⟩ : FinSubring R) = ⟨(N : R), intCast_mem_finSubring N⟩ :=
      Subtype.ext htet4
    rw [heq, standardPart_intCast]
  have h4eq : T ^ (T ^ (T ^ T)) = (N : ℝ) := hw4_st.symm.trans h4N
  rw [PiTower.RealSuperRootBarrier.tetration_four]
  exact h4eq

end StandardPartForcing

/-! ## Section 4: Quadratic Trigonometric Taylor Collapse (Theorem 4.1) & Sharpness Witness -/

section TrigTaylorCollapse

/-- Elementary complex power-telescoping inequality on the closed unit disk:
if `‖a‖ ≤ 1` and `‖b‖ ≤ 1`, then `‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖`. -/
theorem norm_pow_sub_pow_le_of_norm_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖
  | 0 => by simp
  | n + 1 => by
    have ih := norm_pow_sub_pow_le_of_norm_le_one ha hb n
    have hdecomp : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [hdecomp]
    have htri := norm_add_le (a * (a ^ n - b ^ n)) ((a - b) * b ^ n)
    rw [norm_mul, norm_mul, norm_pow] at htri
    have h1 : ‖a‖ * ‖a ^ n - b ^ n‖ ≤ 1 * ((n : ℝ) * ‖a - b‖) :=
      mul_le_mul ha ih (norm_nonneg _) zero_le_one
    have hbn : ‖b‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
    have h2 : ‖a - b‖ * ‖b‖ ^ n ≤ ‖a - b‖ * 1 :=
      mul_le_mul_of_nonneg_left hbn (norm_nonneg _)
    push_cast
    linarith

/-- Standard real quadratic error bound for `Complex.exp (I * x)`:
for all `x : ℝ` with `|x| ≤ 1`, `‖Complex.exp (Complex.I * x) - (1 + Complex.I * x)‖ ≤ x ^ 2`. -/
theorem norm_exp_I_mul_sub_one_sub_I_mul_le {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ))‖ ≤ x ^ 2 := by
  have hcos_abs : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
    rw [abs_le]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
    have h2 := Real.cos_le_one x
    constructor <;> linarith
  have hsin_abs : |Real.sin x - x| ≤ x ^ 2 / 2 := by
    have hx_le1 : |x| ≤ 1 := hx
    rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
    · have hpos : 0 < -x := by linarith
      have h1 : Real.sin (-x) ≤ -x := Real.sin_le hpos.le
      have h2 : (-x) - (-x) ^ 3 / 6 < Real.sin (-x) := Real.sin_gt_sub_cube hpos
      rw [Real.sin_neg] at h1 h2
      have hle1 : -x ≤ 1 := by linarith [(abs_le.mp hx_le1).1]
      have hcube : (-x) ^ 3 ≤ (-x) ^ 2 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith
    · simp
    · have h1 : Real.sin x ≤ x := Real.sin_le hxgt.le
      have h2 : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hxgt
      have hle1 : x ≤ 1 := (abs_le.mp hx_le1).2
      have hcube : x ^ 3 ≤ x ^ 2 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith
  have hnorm_sq :
      ‖Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ))‖ ^ 2 =
        (Real.cos x - 1) ^ 2 + (Real.sin x - x) ^ 2 := by
    have hexp : Complex.exp (Complex.I * (x : ℂ)) =
        ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp]
    have hre : (((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) -
        (1 + Complex.I * (x : ℂ))).re = Real.cos x - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      ring
    have him : (((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) -
        (1 + Complex.I * (x : ℂ))).im = Real.sin x - x := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
      ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hsq_le : (Real.cos x - 1) ^ 2 + (Real.sin x - x) ^ 2 ≤ (x ^ 2) ^ 2 := by
    have h1 : (Real.cos x - 1) ^ 2 ≤ (x ^ 2 / 2) ^ 2 := by
      rw [← sq_abs (Real.cos x - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcos_abs 2
    have h2 : (Real.sin x - x) ^ 2 ≤ (x ^ 2 / 2) ^ 2 := by
      rw [← sq_abs (Real.sin x - x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_abs 2
    nlinarith
  have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ)))]

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Circle elements `(C x, S x)` with `(C x)^2 + (S x)^2 = 1` automatically lie in `FinSubring R`. -/
theorem mem_finSubring_of_sq_add_sq_eq_one {a b : R} (h : a ^ 2 + b ^ 2 = 1) :
    a ∈ FinSubring R ∧ b ∈ FinSubring R := by
  have ha2 : a ^ 2 ≤ 1 := by linarith [sq_nonneg b]
  have hb2 : b ^ 2 ≤ 1 := by linarith [sq_nonneg a]
  have ha : |a| ≤ (1 : ℕ) := by
    rw [Nat.cast_one, abs_le]
    constructor <;> nlinarith
  have hb : |b| ≤ (1 : ℕ) := by
    rw [Nat.cast_one, abs_le]
    constructor <;> nlinarith
  exact ⟨⟨1, ha⟩, ⟨1, hb⟩⟩

/-- **Quadratic Trigonometric Taylor Standard-Part Identity (Theorem 4.1 core):**
Let `(C, S) : R → R × R` be a unit-circle additive trigonometric pair on an ordered field `R`
satisfying the single first-order quadratic Taylor condition `(T_trig)`:
`∀ x : R, |x| ≤ 1 → (C x - 1)^2 + (S x - x)^2 ≤ x^4`.
Then for every `x : FinSubring R`,
`(standardPart R (C x) : ℂ) + I * (standardPart R (S x) : ℂ) = Complex.exp (I * standardPart R x)`. -/
theorem trig_taylor_forces_st_eq_exp (C S : R → R)
    (hC0 : C 0 = 1) (hS0 : S 0 = 0)
    (hCadd : ∀ x y : R, C (x + y) = C x * C y - S x * S y)
    (hSadd : ∀ x y : R, S (x + y) = S x * C y + C x * S y)
    (hunit : ∀ x : R, C x ^ 2 + S x ^ 2 = 1)
    (hTtrig : ∀ x : R, |x| ≤ 1 → (C x - 1) ^ 2 + (S x - x) ^ 2 ≤ x ^ 4)
    (x : FinSubring R) :
    ((standardPart R ⟨C x.1, (mem_finSubring_of_sq_add_sq_eq_one (hunit x.1)).1⟩ : ℝ) : ℂ) +
      Complex.I *
        ((standardPart R ⟨S x.1, (mem_finSubring_of_sq_add_sq_eq_one (hunit x.1)).2⟩ : ℝ) : ℂ) =
      Complex.exp (Complex.I * (standardPart R x : ℂ)) := by
  let f : R → ℂ := fun t =>
    ((standardPart R ⟨C t, (mem_finSubring_of_sq_add_sq_eq_one (hunit t)).1⟩ : ℝ) : ℂ) +
      Complex.I *
        ((standardPart R ⟨S t, (mem_finSubring_of_sq_add_sq_eq_one (hunit t)).2⟩ : ℝ) : ℂ)
  change f x.1 = Complex.exp (Complex.I * (standardPart R x : ℂ))
  have hf_add : ∀ a b : R, f (a + b) = f a * f b := by
    intro a b
    have hCa := (mem_finSubring_of_sq_add_sq_eq_one (hunit a)).1
    have hSa := (mem_finSubring_of_sq_add_sq_eq_one (hunit a)).2
    have hCb := (mem_finSubring_of_sq_add_sq_eq_one (hunit b)).1
    have hSb := (mem_finSubring_of_sq_add_sq_eq_one (hunit b)).2
    have hCab_st :
        standardPart R ⟨C (a + b), (mem_finSubring_of_sq_add_sq_eq_one (hunit (a + b))).1⟩ =
          standardPart R ⟨C a, hCa⟩ * standardPart R ⟨C b, hCb⟩ -
            standardPart R ⟨S a, hSa⟩ * standardPart R ⟨S b, hSb⟩ := by
      have heq : (⟨C (a + b), (mem_finSubring_of_sq_add_sq_eq_one (hunit (a + b))).1⟩ : FinSubring R) =
          ⟨C a, hCa⟩ * ⟨C b, hCb⟩ - ⟨S a, hSa⟩ * ⟨S b, hSb⟩ := Subtype.ext (hCadd a b)
      rw [heq, map_sub, map_mul, map_mul]
    have hSab_st :
        standardPart R ⟨S (a + b), (mem_finSubring_of_sq_add_sq_eq_one (hunit (a + b))).2⟩ =
          standardPart R ⟨S a, hSa⟩ * standardPart R ⟨C b, hCb⟩ +
            standardPart R ⟨C a, hCa⟩ * standardPart R ⟨S b, hSb⟩ := by
      have heq : (⟨S (a + b), (mem_finSubring_of_sq_add_sq_eq_one (hunit (a + b))).2⟩ : FinSubring R) =
          ⟨S a, hSa⟩ * ⟨C b, hCb⟩ + ⟨C a, hCa⟩ * ⟨S b, hSb⟩ := Subtype.ext (hSadd a b)
      rw [heq, map_add, map_mul, map_mul]
    dsimp only [f]
    rw [hCab_st, hSab_st]
    apply Complex.ext
    · simp
    · simp; ring
  have hf_zero : f 0 = 1 := by
    have hC0_st : standardPart R ⟨C 0, (mem_finSubring_of_sq_add_sq_eq_one (hunit 0)).1⟩ = 1 := by
      have heq : (⟨C 0, (mem_finSubring_of_sq_add_sq_eq_one (hunit 0)).1⟩ : FinSubring R) = 1 :=
        Subtype.ext hC0
      rw [heq, map_one]
    have hS0_st : standardPart R ⟨S 0, (mem_finSubring_of_sq_add_sq_eq_one (hunit 0)).2⟩ = 0 := by
      have heq : (⟨S 0, (mem_finSubring_of_sq_add_sq_eq_one (hunit 0)).2⟩ : FinSubring R) = 0 :=
        Subtype.ext hS0
      rw [heq, map_zero]
    dsimp only [f]
    rw [hC0_st, hS0_st]
    simp
  have hf_nat_mul : ∀ (t : R) (n : ℕ), f ((n : R) * t) = (f t) ^ n := by
    intro t n
    induction n with
    | zero => simpa using hf_zero
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul, hf_add, ih, pow_succ]
  have hf_norm : ∀ t : R, ‖f t‖ = 1 := by
    intro t
    have hCt := (mem_finSubring_of_sq_add_sq_eq_one (hunit t)).1
    have hSt := (mem_finSubring_of_sq_add_sq_eq_one (hunit t)).2
    have hsq : standardPart R ⟨C t, hCt⟩ ^ 2 + standardPart R ⟨S t, hSt⟩ ^ 2 = 1 := by
      have heq : (⟨C t, hCt⟩ : FinSubring R) ^ 2 + (⟨S t, hSt⟩ : FinSubring R) ^ 2 = 1 :=
        Subtype.ext (hunit t)
      have hmap := congrArg (standardPart R) heq
      rw [map_add, map_pow, map_pow, map_one] at hmap
      exact hmap
    have hnsq : ‖f t‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (f t).re = standardPart R ⟨C t, hCt⟩ := by simp [f]
      have him : (f t).im = standardPart R ⟨S t, hSt⟩ := by simp [f]
      rw [hre, him]
      nlinarith
    nlinarith [norm_nonneg (f t)]
  have hf_taylor : ∀ u : FinSubring R, |u.1| ≤ 1 →
      ‖f u.1 - (1 + Complex.I * (standardPart R u : ℂ))‖ ≤ (standardPart R u) ^ 2 := by
    intro u hu
    have hCu := (mem_finSubring_of_sq_add_sq_eq_one (hunit u.1)).1
    have hSu := (mem_finSubring_of_sq_add_sq_eq_one (hunit u.1)).2
    have hst_le :
        (standardPart R ⟨C u.1, hCu⟩ - 1) ^ 2 +
          (standardPart R ⟨S u.1, hSu⟩ - standardPart R u) ^ 2 ≤
        (standardPart R u) ^ 4 := by
      have hmono := standardPart_mono
        (x := (⟨C u.1, hCu⟩ - 1 : FinSubring R) ^ 2 + (⟨S u.1, hSu⟩ - u : FinSubring R) ^ 2)
        (y := u ^ 4)
        (by simpa using hTtrig u.1 hu)
      simpa [map_add, map_sub, map_pow, map_one] using hmono
    have hnsq : ‖f u.1 - (1 + Complex.I * (standardPart R u : ℂ))‖ ^ 2 =
        (standardPart R ⟨C u.1, hCu⟩ - 1) ^ 2 +
          (standardPart R ⟨S u.1, hSu⟩ - standardPart R u) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (f u.1 - (1 + Complex.I * (standardPart R u : ℂ))).re =
          standardPart R ⟨C u.1, hCu⟩ - 1 := by simp [f]
      have him : (f u.1 - (1 + Complex.I * (standardPart R u : ℂ))).im =
          standardPart R ⟨S u.1, hSu⟩ - standardPart R u := by simp [f]
      rw [hre, him]
      ring
    have h4 : (standardPart R u) ^ 4 = ((standardPart R u) ^ 2) ^ 2 := by ring
    rw [h4] at hst_le
    nlinarith [norm_nonneg (f u.1 - (1 + Complex.I * (standardPart R u : ℂ))),
      sq_nonneg (standardPart R u)]
  -- Telescope at `u = x / n` for arbitrarily large `n : ℕ`.
  by_contra hne
  have hdist_pos : 0 < ‖f x.1 - Complex.exp (Complex.I * (standardPart R x : ℂ))‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rcases x.2 with ⟨M, hMx⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * (standardPart R x) ^ 2 /
    ‖f x.1 - Complex.exp (Complex.I * (standardPart R x : ℂ))‖)
  let n : ℕ := max (max M 1) N0
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right M 1) (le_max_left _ _))
  have hn_posR : (0 : R) < (n : R) := Nat.cast_pos.mpr hn_pos
  have hn_geM : (M : R) ≤ (n : R) := by
    exact_mod_cast le_trans (le_max_left M 1) (le_max_left _ _)
  have hn_geN0 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right _ _
  have hinv_fin : ((n : R)⁻¹) ∈ FinSubring R := by
    have hq : (((n : ℚ)⁻¹ : ℚ) : R) = (n : R)⁻¹ := by push_cast; rfl
    rw [← hq]
    exact ratCast_mem_finSubring (R := R) (n : ℚ)⁻¹
  let u : FinSubring R := x * ⟨(n : R)⁻¹, hinv_fin⟩
  have hu_le1 : |u.1| ≤ 1 := by
    change |x.1 * (n : R)⁻¹| ≤ 1
    rw [abs_mul, abs_inv, abs_of_pos hn_posR]
    calc |x.1| * (n : R)⁻¹ ≤ (n : R) * (n : R)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_trans hMx hn_geM) (inv_nonneg.mpr hn_posR.le)
      _ = 1 := mul_inv_cancel₀ hn_posR.ne'
  have hstu : standardPart R u = standardPart R x / (n : ℝ) := by
    have hinv_st : standardPart R ⟨(n : R)⁻¹, hinv_fin⟩ = ((n : ℝ))⁻¹ := by
      have heq : (⟨(n : R)⁻¹, hinv_fin⟩ : FinSubring R) =
          ⟨(((n : ℚ)⁻¹ : ℚ) : R), ratCast_mem_finSubring (n : ℚ)⁻¹⟩ := by
        apply Subtype.ext; push_cast; rfl
      rw [heq, standardPart_ratCast]
      push_cast; rfl
    change standardPart R (x * ⟨(n : R)⁻¹, hinv_fin⟩) = _
    rw [map_mul, hinv_st, div_eq_mul_inv]
  have hstu_le1 : |standardPart R u| ≤ 1 := by
    have h1 := abs_le.mp hu_le1
    rw [abs_le]
    constructor
    · have hlo : ((-1 : ℚ) : R) ≤ u.1 := by simpa using h1.1
      change (-1 : ℝ) ≤ stVal u
      simpa using rat_le_stVal hlo
    · have hhi : u.1 ≤ ((1 : ℚ) : R) := by simpa using h1.2
      change stVal u ≤ (1 : ℝ)
      simpa using stVal_le_rat hhi
  have hnx : (n : R) * u.1 = x.1 := by
    change (n : R) * (x.1 * (n : R)⁻¹) = x.1
    rw [mul_comm x.1, ← mul_assoc, mul_inv_cancel₀ hn_posR.ne', one_mul]
  have ha_pow : (f u.1) ^ n = f x.1 := by rw [← hf_nat_mul, hnx]
  have hb_pow : (Complex.exp (Complex.I * (standardPart R u : ℂ))) ^ n =
      Complex.exp (Complex.I * (standardPart R x : ℂ)) := by
    rw [← Complex.exp_nat_mul, hstu]
    congr 1
    have hn_neC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    push_cast
    field_simp [hn_neC]
  have hb_norm : ‖Complex.exp (Complex.I * (standardPart R u : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hstep1 : ‖f x.1 - Complex.exp (Complex.I * (standardPart R x : ℂ))‖ ≤
      (n : ℝ) * ‖f u.1 - Complex.exp (Complex.I * (standardPart R u : ℂ))‖ := by
    rw [← ha_pow, ← hb_pow]
    exact norm_pow_sub_pow_le_of_norm_le_one (hf_norm u.1).le hb_norm.le n
  have hstep2 : ‖f u.1 - Complex.exp (Complex.I * (standardPart R u : ℂ))‖ ≤
      2 * (standardPart R u) ^ 2 := by
    have hdecomp : f u.1 - Complex.exp (Complex.I * (standardPart R u : ℂ)) =
        (f u.1 - (1 + Complex.I * (standardPart R u : ℂ))) -
          (Complex.exp (Complex.I * (standardPart R u : ℂ)) -
            (1 + Complex.I * (standardPart R u : ℂ))) := by ring
    rw [hdecomp]
    have htri := norm_sub_le (f u.1 - (1 + Complex.I * (standardPart R u : ℂ)))
      (Complex.exp (Complex.I * (standardPart R u : ℂ)) - (1 + Complex.I * (standardPart R u : ℂ)))
    have h1 := hf_taylor u hu_le1
    have h2 := norm_exp_I_mul_sub_one_sub_I_mul_le hstu_le1
    linarith
  have hbound : ‖f x.1 - Complex.exp (Complex.I * (standardPart R x : ℂ))‖ ≤
      2 * (standardPart R x) ^ 2 / (n : ℝ) := by
    have hmul := le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg n))
    rw [hstu] at hmul
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsimp : (n : ℝ) * (2 * (standardPart R x / (n : ℝ)) ^ 2) =
        2 * (standardPart R x) ^ 2 / (n : ℝ) := by
      field_simp [hn_pos_real.ne']
    linarith
  have hn_gt : 2 * (standardPart R x) ^ 2 /
      ‖f x.1 - Complex.exp (Complex.I * (standardPart R x : ℂ))‖ < (n : ℝ) :=
    lt_of_lt_of_le hN0 hn_geN0
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hstrict : 2 * (standardPart R x) ^ 2 / (n : ℝ) <
      ‖f x.1 - Complex.exp (Complex.I * (standardPart R x : ℂ))‖ := by
    rw [div_lt_iff₀ hn_pos_real]
    have := (div_lt_iff₀ hdist_pos).mp hn_gt
    linarith
  linarith

/-- **Theorem 4.1(1) (`T_trig` forces `standardPart R π_R = Real.pi`):**
Under the quadratic trigonometric Taylor condition `(T_trig)`, any `πR ∈ (3, 4)` in `R` satisfying
`C πR = -1` and `S πR = 0` (`E(i * πR) = -1`) necessarily has `standardPart R πR = Real.pi`. -/
theorem trig_taylor_forces_st_pi_eq_real_pi (C S : R → R)
    (hC0 : C 0 = 1) (hS0 : S 0 = 0)
    (hCadd : ∀ x y : R, C (x + y) = C x * C y - S x * S y)
    (hSadd : ∀ x y : R, S (x + y) = S x * C y + C x * S y)
    (hunit : ∀ x : R, C x ^ 2 + S x ^ 2 = 1)
    (hTtrig : ∀ x : R, |x| ≤ 1 → (C x - 1) ^ 2 + (S x - x) ^ 2 ≤ x ^ 4)
    {πR : R} (h3 : 3 < πR) (h4 : πR < 4) (hCπ : C πR = -1) (hSπ : S πR = 0) :
    ∃ hπ_fin : πR ∈ FinSubring R, standardPart R ⟨πR, hπ_fin⟩ = Real.pi := by
  have hπ_fin : πR ∈ FinSubring R :=
    mem_finSubring_of_bounds (a := 3) (b := 4) (by simpa using h3.le) (by simpa using h4.le)
  refine ⟨hπ_fin, ?_⟩
  have hexp := trig_taylor_forces_st_eq_exp C S hC0 hS0 hCadd hSadd hunit hTtrig ⟨πR, hπ_fin⟩
  have hC_st : standardPart R ⟨C πR, (mem_finSubring_of_sq_add_sq_eq_one (hunit πR)).1⟩ = -1 := by
    have heq : (⟨C πR, (mem_finSubring_of_sq_add_sq_eq_one (hunit πR)).1⟩ : FinSubring R) = -1 :=
      Subtype.ext hCπ
    rw [heq, map_neg, map_one]
  have hS_st : standardPart R ⟨S πR, (mem_finSubring_of_sq_add_sq_eq_one (hunit πR)).2⟩ = 0 := by
    have heq : (⟨S πR, (mem_finSubring_of_sq_add_sq_eq_one (hunit πR)).2⟩ : FinSubring R) = 0 :=
      Subtype.ext hSπ
    rw [heq, map_zero]
  rw [hC_st, hS_st] at hexp
  have hexp_neg1 : Complex.exp (Complex.I * (standardPart R ⟨πR, hπ_fin⟩ : ℂ)) = -1 := by
    simpa using hexp.symm
  have hsin0 : Real.sin (standardPart R ⟨πR, hπ_fin⟩) = 0 := by
    have him := congrArg Complex.im hexp_neg1
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_im, Complex.one_im, mul_one, mul_zero,
      add_zero, zero_add, neg_zero] at him
    exact him
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  have hlo3 : (3 : ℝ) ≤ standardPart R ⟨πR, hπ_fin⟩ := by
    change (3 : ℝ) ≤ stVal ⟨πR, hπ_fin⟩
    simpa using rat_le_stVal (x := ⟨πR, hπ_fin⟩) (r := 3) (by simpa using h3.le)
  have hhi4 : standardPart R ⟨πR, hπ_fin⟩ ≤ (4 : ℝ) := by
    change stVal ⟨πR, hπ_fin⟩ ≤ (4 : ℝ)
    simpa using stVal_le_rat (x := ⟨πR, hπ_fin⟩) (r := 4) (by simpa using h4.le)
  rw [← hk] at hlo3 hhi4
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hk_pos : (0 : ℤ) < k := by
    by_contra hle
    push Not at hle
    have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
    have hprod : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hkR (by linarith)
    linarith
  have hk_lt2 : k < 2 := by
    by_contra hge
    push Not at hge
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    have hprod : (6 : ℝ) < (k : ℝ) * Real.pi := by nlinarith
    linarith
  have hk1 : k = 1 := by omega
  rw [← hk, hk1]
  simp

/-- **Theorem 4.1(2) (Exact Ordered-Trig Barrier Collapse for Standard Integers):**
In ANY strictly ordered field `R` with strictly increasing exponential `E` and unit-circle
trigonometric pair `(C, S)` satisfying `(T_trig)`, if `3 < πR < 4`, `E ℓ = πR`,
`C πR = -1`, `S πR = 0`, and `towerE E ℓ 4 = N` (`N : ℤ`), then
**`PiTower.FrozenRound4.tetration Real.pi 4 = N` in standard `ℝ`**! -/
theorem ordered_trig_collapse_int (E C S : R → R)
    (hE0 : E 0 = 1) (hEadd : ∀ x y : R, E (x + y) = E x * E y) (hEmono : StrictMono E)
    (hC0 : C 0 = 1) (hS0 : S 0 = 0)
    (hCadd : ∀ x y : R, C (x + y) = C x * C y - S x * S y)
    (hSadd : ∀ x y : R, S (x + y) = S x * C y + C x * S y)
    (hunit : ∀ x : R, C x ^ 2 + S x ^ 2 = 1)
    (hTtrig : ∀ x : R, |x| ≤ 1 → (C x - 1) ^ 2 + (S x - x) ^ 2 ≤ x ^ 4)
    {πR ℓ : R} (h3 : 3 < πR) (h4 : πR < 4) (hEℓ : E ℓ = πR)
    (hCπ : C πR = -1) (hSπ : S πR = 0)
    {N : ℤ} (htet4 : towerE E ℓ 4 = (N : R)) :
    PiTower.FrozenRound4.tetration Real.pi 4 = (N : ℝ) := by
  obtain ⟨hπ_fin, hπ_st⟩ :=
    trig_taylor_forces_st_pi_eq_real_pi C S hC0 hS0 hCadd hSadd hunit hTtrig h3 h4 hCπ hSπ
  have hgt1 : 1 < standardPart R ⟨πR, hπ_fin⟩ := by rw [hπ_st]; linarith [Real.pi_gt_three]
  have hforce := standard_part_forcing_of_monotone_exp hE0 hEadd hEmono hπ_fin hEℓ hgt1 htet4
  rwa [hπ_st] at hforce

/-- **Theorem 4.1(3) (Full Shepherdson Integer-Part Ordered-Trig Collapse):**
Combining Theorem 2.1, Corollary 2.2, Lemma 3.1, and Theorem 4.1(1)–(2): in ANY strictly ordered
field `R` with Shepherdson integer part `Z`, strictly increasing exponential homomorphism `E`
(with `E ℓ₃ = 3, E ℓ₄ = 4`), and unit-circle trigonometric pair `(C, S)` satisfying `(T_trig)`,
if `3 < πR < 4`, `E ℓ = πR`, `C πR = -1`, `S πR = 0`, and `towerE E ℓ 4 ∈ Z`, then
**`∃ N : ℤ, PiTower.FrozenRound4.tetration Real.pi 4 = N` in standard `ℝ`**! -/
theorem ordered_trig_collapse_shepherdson (Z : Subring R) (hZ : IsShepherdsonIntegerPart Z)
    (E C S : R → R)
    (hE0 : E 0 = 1) (hEadd : ∀ x y : R, E (x + y) = E x * E y) (hEmono : StrictMono E)
    (hC0 : C 0 = 1) (hS0 : S 0 = 0)
    (hCadd : ∀ x y : R, C (x + y) = C x * C y - S x * S y)
    (hSadd : ∀ x y : R, S (x + y) = S x * C y + C x * S y)
    (hunit : ∀ x : R, C x ^ 2 + S x ^ 2 = 1)
    (hTtrig : ∀ x : R, |x| ≤ 1 → (C x - 1) ^ 2 + (S x - x) ^ 2 ≤ x ^ 4)
    {πR ℓ ℓ₃ ℓ₄ : R} (h3 : 3 < πR) (h4 : πR < 4)
    (hEℓ : E ℓ = πR) (hE3 : E ℓ₃ = 3) (hE4 : E ℓ₄ = 4)
    (hCπ : C πR = -1) (hSπ : S πR = 0)
    (hmemZ : towerE E ℓ 4 ∈ Z) :
    ∃ N : ℤ, PiTower.FrozenRound4.tetration Real.pi 4 = (N : ℝ) := by
  have hiff :=
    (tower_three_four_shepherdson_iff_int_cast hZ hE0 hEadd hEmono h3 h4 hEℓ hE3 hE4).2
  obtain ⟨N, hN⟩ := hiff.mp hmemZ
  exact ⟨N, ordered_trig_collapse_int E C S hE0 hEadd hEmono hC0 hS0 hCadd hSadd
    hunit hTtrig h3 h4 hEℓ hCπ hSπ hN⟩

end TrigTaylorCollapse

/-! ## Section 5: Sharpness Counterexample Without `(T_trig)` (Remark 4.3) -/

/-- **O3 Sharpness of `(T_trig)` (Remark 4.3):**
Dropping `(T_trig)` breaks the collapse even in standard `ℝ`: for every integer `N` strictly
between `tetration 3 4` and `tetration 4 4`, the rescaled trigonometric pair
`C_b(x) = Real.cos ((Real.pi / t_N) * x)`, `S_b(x) = Real.sin ((Real.pi / t_N) * x)`
paired with `E = Real.exp` satisfies EVERY ordered exponential law (including `1 + x ≤ E x`),
every circle addition law, `3 < t_N < 4`, `C_b t_N = -1`, `S_b t_N = 0`, AND
`towerE Real.exp (Real.log t_N) 4 = (N : ℝ)` (a standard integer!). -/
theorem decoupled_trig_model_without_T_trig (N : ℤ)
    (h3 : PiTower.FrozenRound4.tetration 3 4 < (N : ℝ))
    (h4 : (N : ℝ) < PiTower.FrozenRound4.tetration 4 4) :
    ∃ (C S : ℝ → ℝ) (t ℓ : ℝ),
      (∀ x : ℝ, 1 + x ≤ Real.exp x) ∧
      C 0 = 1 ∧ S 0 = 0 ∧
      (∀ x y : ℝ, C (x + y) = C x * C y - S x * S y) ∧
      (∀ x y : ℝ, S (x + y) = S x * C y + C x * S y) ∧
      (∀ x : ℝ, C x ^ 2 + S x ^ 2 = 1) ∧
      3 < t ∧ t < 4 ∧ Real.exp ℓ = t ∧
      C t = -1 ∧ S t = 0 ∧
      towerE Real.exp ℓ 4 = (N : ℝ) := by
  obtain ⟨t, ⟨ht3, ht4, htet4⟩, _⟩ :=
    PiTower.RealSuperRootBarrier.existsUnique_superroot_in_three_four N h3 h4
  have ht_pos : 0 < t := by linarith
  let b : ℝ := Real.pi / t
  let C : ℝ → ℝ := fun x => Real.cos (b * x)
  let S : ℝ → ℝ := fun x => Real.sin (b * x)
  refine ⟨C, S, t, Real.log t, ?_, ?_, ?_, ?_, ?_, ?_, ht3, ht4, Real.exp_log ht_pos, ?_, ?_, ?_⟩
  · intro x; linarith [Real.add_one_le_exp x]
  · simp [C]
  · simp [S]
  · intro x y; dsimp only [C, S]; rw [mul_add, Real.cos_add]
  · intro x y; dsimp only [C, S]; rw [mul_add, Real.sin_add]
  · intro x; dsimp only [C, S]; exact Real.cos_sq_add_sin_sq (b * x)
  · dsimp only [C, b]
    rw [div_mul_cancel₀ _ ht_pos.ne', Real.cos_pi]
  · dsimp only [S, b]
    rw [div_mul_cancel₀ _ ht_pos.ne', Real.sin_pi]
  · have hstep : ∀ h : ℕ, towerE Real.exp (Real.log t) h = PiTower.FrozenRound4.tetration t h := by
      intro h
      induction h with
      | zero => rfl
      | succ h ih =>
        simp only [towerE, PiTower.FrozenRound4.tetration, ih]
        rw [Real.rpow_def_of_pos ht_pos, mul_comm]
    rw [hstep 4, htet4]

end PiTower.OrderedTrigCollapse
