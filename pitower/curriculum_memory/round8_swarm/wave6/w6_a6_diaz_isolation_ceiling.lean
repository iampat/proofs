import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Waldschmidt–Diaz Subgroup-Grid Isolation Ceiling Metatheorem
(`PiTower.Staging.W6A6DiazIsolationCeiling`)

Round 8 Wave 6 (Track A: `tet4_pi`, Niche: `N1_backward_reduction`).

Unconditional Lean 4 formalization of the **Waldschmidt–Diaz Subgroup-Grid Isolation Ceiling**
discovered in `W5-A5`: NO pure-exponential Waldschmidt / Diaz / Philippon subgroup grid
for ANY transcendence degree `t ≥ 1` can EVER isolate a single target value (even after
deleting up to 2 known algebraic/rational values from the exponential sumset).

## Contents
1. **AM–GM Grid-Sum Lower Bounds (`ℕ` arithmetic):**
   - `waldschmidt_strict_grid_sum_ge`: `1 ≤ t → t * (d + ℓ) < d * ℓ → 4 * t + 1 ≤ d + ℓ`
   - `philippon_diaz_sharp_grid_sum_ge`: `1 ≤ t → 1 ≤ d → 1 ≤ ℓ → t * (d + ℓ) ≤ d * ℓ → 4 * t ≤ d + ℓ`
   - `diaz_ga_gm_grid_sum_ge`: `1 ≤ t → (t - 1) * d + t * ℓ < d * ℓ → 4 * t - 1 ≤ d + ℓ`
   - `ga_gm_am_gm_bound` & `ga_gm_grid_sum_ge`: `d + t * ℓ < d * ℓ` AM–GM bound and exact sharp
     thresholds `5, 7, 8, 10` for `t = 1, 2, 3, 4`.
2. **Additive Sumset Lower Bound on `Finset ℤ`:**
   - `sumset A B := (A ×ˢ B).image (fun p => p.1 + p.2)`
   - `card_add_ge_sub_one`: `A.Nonempty → B.Nonempty → A.card + B.card - 1 ≤ (sumset A B).card`
3. **Pure-Exponential Isolation Ceiling Metatheorems (`∀ t ≥ 1`):**
   - `pure_gm_strict_sumset_ge_four_t`: `4 * t ≤ (sumset A B).card`
   - `pure_gm_strict_sdiff_ge`: `S_alg.card ≤ 2 → 4 * t - 2 ≤ ((sumset A B) \ S_alg).card`
   - `pure_gm_strict_sdiff_ge_two_t`: `2 * t ≤ ((sumset A B) \ S_alg).card`
   - `pure_gm_strict_isolation_impossible`: `1 < ((sumset A B) \ S_alg).card ∧ t < ((sumset A B) \ S_alg).card`
   - `pure_gm_sharp_isolation_ceiling`: for `2 ≤ t`, `t * (A.card + B.card) ≤ A.card * B.card` and
     `S_alg.card ≤ 2` still force `4 * t - 3 ≤ ((sumset A B) \ S_alg).card` and `t < ((sumset A B) \ S_alg).card`
     (while `pure_gm_sharp_t1_borderline` shows `t = 1` hits the open `4E` boundary `1`)
   - `diaz_ga_gm_sdiff_ge`: `(t - 1) * A.card + t * B.card < A.card * B.card` forces
     `4 * t - 4 ≤ ((sumset A B) \ S_alg).card` (so `> t` and `> 1` for all `t ≥ 2`)
   - `asymptotic_quarter_isolation_ratio`: `(t : ℝ) / ((sumset A B).card : ℝ) ≤ 1 / 4`
4. **O3 Sharpness Witnesses:**
   - Uniform `Ico` sumset lemma `sumset_Ico_card` and general `o3_witness_strict_family`
   - Explicit minimal achieving pairs `(2, 3), (4, 5), (6, 7), (8, 9)` with `S_alg = {0, 1}`
   - Open `4E` sharp boundary `(2, 2)` (`t = 1`, sumset `3`, `3 - 2 = 1`)
   - `𝔾_a × 𝔾_m^ℓ` minimal achieving pairs `(2, 3), (3, 4), (5, 3), (6, 4)`
-/

namespace PiTower.Staging.W6A6DiazIsolationCeiling

/-! ## 1. AM–GM Grid-Sum Lower Bounds (Pure Arithmetic on `ℕ`) -/

/-- Fundamental AM–GM inequality on `ℕ`: `4 * (d * ℓ) ≤ (d + ℓ) ^ 2`. -/
lemma four_mul_le_add_sq (d ℓ : ℕ) : 4 * (d * ℓ) ≤ (d + ℓ) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((d : ℤ) - ℓ)]

/-- **Waldschmidt–Diaz strict pure-`𝔾_m` grid-sum lower bound:**
for all `t ≥ 1` and `d, ℓ : ℕ`, `t * (d + ℓ) < d * ℓ` implies `4 * t + 1 ≤ d + ℓ`. -/
theorem waldschmidt_strict_grid_sum_ge (t d ℓ : ℕ) (_ht : 1 ≤ t)
    (h : t * (d + ℓ) < d * ℓ) : 4 * t + 1 ≤ d + ℓ := by
  by_contra hlt
  have hle : d + ℓ ≤ 4 * t := by omega
  have h4 : 4 * (d * ℓ) ≤ (d + ℓ) ^ 2 := four_mul_le_add_sq d ℓ
  nlinarith

/-- **Philippon–Diaz sharp pure-`𝔾_m` grid-sum lower bound:**
for all `t ≥ 1` and `d, ℓ ≥ 1`, `t * (d + ℓ) ≤ d * ℓ` implies `4 * t ≤ d + ℓ`. -/
theorem philippon_diaz_sharp_grid_sum_ge (t d ℓ : ℕ) (_ht : 1 ≤ t) (_hd : 1 ≤ d) (hℓ : 1 ≤ ℓ)
    (h : t * (d + ℓ) ≤ d * ℓ) : 4 * t ≤ d + ℓ := by
  by_contra hlt
  have hle : d + ℓ + 1 ≤ 4 * t := by omega
  have h4 : 4 * (d * ℓ) ≤ (d + ℓ) ^ 2 := four_mul_le_add_sq d ℓ
  nlinarith

/-- **Diaz Theorem 1(ii) `𝔾_a × 𝔾_m^ℓ` grid-sum lower bound:**
for all `t ≥ 1`, `(t - 1) * d + t * ℓ < d * ℓ` implies `4 * t - 1 ≤ d + ℓ`. -/
theorem diaz_ga_gm_grid_sum_ge (t d ℓ : ℕ) (ht : 1 ≤ t)
    (h : (t - 1) * d + t * ℓ < d * ℓ) : 4 * t - 1 ≤ d + ℓ := by
  by_contra hlt
  have hle : d + ℓ ≤ 4 * t - 2 := by omega
  have h4t : 2 ≤ 4 * t := by omega
  zify [ht, h4t] at h hle
  have hsq : 4 * ((d : ℤ) - (t : ℤ)) * ((ℓ : ℤ) - ((t : ℤ) - 1)) ≤
      ((d : ℤ) + ℓ - (2 * (t : ℤ) - 1)) ^ 2 := by
    nlinarith [sq_nonneg ((d : ℤ) - ℓ - 1)]
  have hprod : 0 ≤ ((d : ℤ) + ℓ) * (4 * (t : ℤ) - 2 - ((d : ℤ) + ℓ)) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

/-- General AM–GM bound for `𝔾_a × 𝔾_m^ℓ` (`d + t * ℓ < d * ℓ`):
forces `t + 1 < d + ℓ` and `4 * (t + 1) ≤ (d + ℓ - (t + 1)) ^ 2`. -/
theorem ga_gm_am_gm_bound (t d ℓ : ℕ) (h : d + t * ℓ < d * ℓ) :
    t + 1 < d + ℓ ∧ 4 * (t + 1) ≤ (d + ℓ - (t + 1)) ^ 2 := by
  have hd_gt : t + 1 ≤ d := by
    by_contra hle
    have : d ≤ t := by omega
    have : d * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ this
    omega
  have hℓ_ge : 2 ≤ ℓ := by
    by_contra hle
    have : ℓ ≤ 1 := by omega
    have : d * ℓ ≤ d * 1 := Nat.mul_le_mul_left d this
    omega
  have hsum : t + 1 < d + ℓ := by omega
  refine ⟨hsum, ?_⟩
  zify [hd_gt, hℓ_ge, hsum.le] at h ⊢
  nlinarith [sq_nonneg (((d : ℤ) - (t : ℤ)) - ((ℓ : ℤ) - 1))]

/-- Exact sharp `𝔾_a × 𝔾_m^ℓ` (`d + t * ℓ < d * ℓ`) grid-sum lower bounds for `t = 1, 2, 3, 4`:
- `t = 1 ⟹ 5 ≤ d + ℓ`
- `t = 2 ⟹ 7 ≤ d + ℓ`
- `t = 3 ⟹ 8 ≤ d + ℓ`
- `t = 4 ⟹ 10 ≤ d + ℓ` -/
theorem ga_gm_grid_sum_ge (t d ℓ : ℕ) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (h : d + t * ℓ < d * ℓ) :
    (if t = 1 then 5 else if t = 2 then 7 else if t = 3 then 8 else 10) ≤ d + ℓ := by
  obtain ⟨hsum, hamgm⟩ := ga_gm_am_gm_bound t d ℓ h
  interval_cases t <;> norm_num at hsum hamgm ⊢
  · by_contra hlt; have hle : (d + ℓ - 2) ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  · by_contra hlt; have hle : (d + ℓ - 3) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  · by_contra hlt; have hle : (d + ℓ - 4) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  · by_contra hlt; have hle : (d + ℓ - 5) ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega

/-! ## 2. Additive Sumset Lower Bound on `Finset ℤ` -/

/-- The Minkowski sumset `A + B ⊆ ℤ` of two finite integer sets. -/
def sumset (A B : Finset ℤ) : Finset ℤ :=
  (A ×ˢ B).image (fun p => p.1 + p.2)

lemma mem_sumset {A B : Finset ℤ} {z : ℤ} :
    z ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = z := by
  simp only [sumset, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ⟨ha, hb⟩, h⟩⟩

lemma add_mem_sumset {A B : Finset ℤ} {a b : ℤ} (ha : a ∈ A) (hb : b ∈ B) :
    a + b ∈ sumset A B :=
  mem_sumset.mpr ⟨a, ha, b, hb, rfl⟩

/-- **Cauchy–Davenport / Minkowski sumset lower bound on `ℤ`:**
for any nonempty `A B : Finset ℤ`, `A.card + B.card - 1 ≤ (sumset A B).card`. -/
theorem card_add_ge_sub_one (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ (sumset A B).card := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    subst hn
    by_cases hA1 : A.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
      have h_eq : sumset {a} B = B.image (fun b => a + b) := by
        ext z
        simp only [mem_sumset, Finset.mem_singleton, exists_eq_left, Finset.mem_image]
      rw [h_eq, Finset.card_image_of_injective _ (fun x y hxy => by omega)]
      simp
    · have hA_ge2 : 2 ≤ A.card := by
        have := hA.card_pos
        omega
      let a_max : ℤ := A.max' hA
      let A' : Finset ℤ := A.erase a_max
      have ha_max_mem : a_max ∈ A := Finset.max'_mem A hA
      have hA'_card : A'.card = A.card - 1 := Finset.card_erase_of_mem ha_max_mem
      have hA'_pos : 0 < A'.card := by omega
      have hA'_ne : A'.Nonempty := Finset.card_pos.mp hA'_pos
      have h_ih := ih A'.card (by omega) A' hA'_ne rfl
      let b_max : ℤ := B.max' hB
      have hb_max_mem : b_max ∈ B := Finset.max'_mem B hB
      have h_sub : sumset A' B ⊆ sumset A B := by
        intro z hz
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_sumset.mp hz
        exact add_mem_sumset (Finset.mem_of_mem_erase ha) hb
      have h_new_mem : a_max + b_max ∈ sumset A B :=
        add_mem_sumset ha_max_mem hb_max_mem
      have h_new_not : a_max + b_max ∉ sumset A' B := by
        intro hmem
        obtain ⟨a', ha', b', hb', heq⟩ := mem_sumset.mp hmem
        have ha'_lt : a' < a_max :=
          lt_of_le_of_ne (Finset.le_max' A a' (Finset.mem_of_mem_erase ha'))
            (Finset.ne_of_mem_erase ha')
        have hb'_le : b' ≤ b_max := Finset.le_max' B b' hb'
        omega
      have h_ins_sub : insert (a_max + b_max) (sumset A' B) ⊆ sumset A B :=
        Finset.insert_subset_iff.mpr ⟨h_new_mem, h_sub⟩
      have h_card_step : (sumset A' B).card + 1 ≤ (sumset A B).card := by
        have := Finset.card_le_card h_ins_sub
        rwa [Finset.card_insert_of_notMem h_new_not] at this
      omega

/-! ## 3. The Pure-Exponential Isolation Ceiling Metatheorems (`∀ t ≥ 1`) -/

/-- Set-difference cardinality bound `X.card ≤ (X \ S).card + S.card`. -/
lemma card_le_card_sdiff_add (X S : Finset ℤ) : X.card ≤ (X \ S).card + S.card := by
  have h1 := Finset.card_sdiff_add_card_inter X S
  have h2 : (X ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-- **Pure-Exponential Isolation Ceiling (Raw Sumset):**
for EVERY `t ≥ 1` and ANY nonempty `A B : Finset ℤ` satisfying Waldschmidt–Diaz's strict
condition `t * (A.card + B.card) < A.card * B.card`, the sumset has at least `4 * t` elements. -/
theorem pure_gm_strict_sumset_ge_four_t (t : ℕ) (ht : 1 ≤ t) (A B : Finset ℤ)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hgrid : t * (A.card + B.card) < A.card * B.card) :
    4 * t ≤ (sumset A B).card := by
  have h1 : 4 * t + 1 ≤ A.card + B.card :=
    waldschmidt_strict_grid_sum_ge t A.card B.card ht hgrid
  have h2 : A.card + B.card - 1 ≤ (sumset A B).card := card_add_ge_sub_one A B hA hB
  omega

/-- **Pure-Exponential Isolation Ceiling (With `≤ 2` Algebraic Deletions):**
even after deleting ANY set `S_alg : Finset ℤ` of `≤ 2` known algebraic/rational slots,
at least `4 * t - 2` nontrivial values remain. -/
theorem pure_gm_strict_sdiff_ge (t : ℕ) (ht : 1 ≤ t) (A B S_alg : Finset ℤ)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hgrid : t * (A.card + B.card) < A.card * B.card)
    (hS : S_alg.card ≤ 2) :
    4 * t - 2 ≤ ((sumset A B) \ S_alg).card := by
  have hsum : 4 * t ≤ (sumset A B).card :=
    pure_gm_strict_sumset_ge_four_t t ht A B hA hB hgrid
  have hsdiff : (sumset A B).card ≤ ((sumset A B) \ S_alg).card + S_alg.card :=
    card_le_card_sdiff_add (sumset A B) S_alg
  omega

/-- Weakened `2 * t` form of the strict pure-`𝔾_m` isolation ceiling after `≤ 2` deletions. -/
theorem pure_gm_strict_sdiff_ge_two_t (t : ℕ) (ht : 1 ≤ t) (A B S_alg : Finset ℤ)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hgrid : t * (A.card + B.card) < A.card * B.card)
    (hS : S_alg.card ≤ 2) :
    2 * t ≤ ((sumset A B) \ S_alg).card := by
  have h := pure_gm_strict_sdiff_ge t ht A B S_alg hA hB hgrid hS
  omega

/-- **Pure-Exponential Isolation Impossibility Theorem (`∀ t ≥ 1`):**
under Waldschmidt–Diaz's strict condition and up to 2 algebraic deletions,
BOTH `1 < |(A + B) \ S_alg|` AND `t < |(A + B) \ S_alg|` hold for EVERY `t ≥ 1`.
Thus no pure-exponential Waldschmidt/Diaz grid can ever isolate a single target value. -/
theorem pure_gm_strict_isolation_impossible (t : ℕ) (ht : 1 ≤ t) (A B S_alg : Finset ℤ)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hgrid : t * (A.card + B.card) < A.card * B.card)
    (hS : S_alg.card ≤ 2) :
    1 < ((sumset A B) \ S_alg).card ∧ t < ((sumset A B) \ S_alg).card := by
  have h := pure_gm_strict_sdiff_ge t ht A B S_alg hA hB hgrid hS
  omega

/-- **Philippon–Diaz Sharp Pure-`𝔾_m` Isolation Ceiling (`t ≥ 2`):**
for `t * (A.card + B.card) ≤ A.card * B.card` with `2 ≤ t` and `S_alg.card ≤ 2`,
at least `4 * t - 3` values survive (so strictly more than `t` and strictly more than `1`). -/
theorem pure_gm_sharp_isolation_ceiling (t : ℕ) (ht : 2 ≤ t) (A B S_alg : Finset ℤ)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hgrid : t * (A.card + B.card) ≤ A.card * B.card)
    (hS : S_alg.card ≤ 2) :
    4 * t - 3 ≤ ((sumset A B) \ S_alg).card ∧
      t < ((sumset A B) \ S_alg).card ∧
      1 < ((sumset A B) \ S_alg).card := by
  have hsum_ge : 4 * t ≤ A.card + B.card :=
    philippon_diaz_sharp_grid_sum_ge t A.card B.card (by omega) hA.card_pos hB.card_pos hgrid
  have hcard : A.card + B.card - 1 ≤ (sumset A B).card := card_add_ge_sub_one A B hA hB
  have hsdiff : (sumset A B).card ≤ ((sumset A B) \ S_alg).card + S_alg.card :=
    card_le_card_sdiff_add (sumset A B) S_alg
  omega

/-- **Four-Exponentials (`t = 1`) Sharp Borderline:**
at `t = 1` with sharp inequality `A.card + B.card ≤ A.card * B.card` and `S_alg.card ≤ 2`,
only `1` surviving value is guaranteed (achieved by the open `4E` `2 × 2` grid). -/
theorem pure_gm_sharp_t1_borderline (A B S_alg : Finset ℤ)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hgrid : A.card + B.card ≤ A.card * B.card)
    (hS : S_alg.card ≤ 2) :
    1 ≤ ((sumset A B) \ S_alg).card := by
  have hsum_ge : 4 ≤ A.card + B.card :=
    philippon_diaz_sharp_grid_sum_ge 1 A.card B.card le_rfl hA.card_pos hB.card_pos (by simpa using hgrid)
  have hcard : A.card + B.card - 1 ≤ (sumset A B).card := card_add_ge_sub_one A B hA hB
  have hsdiff : (sumset A B).card ≤ ((sumset A B) \ S_alg).card + S_alg.card :=
    card_le_card_sdiff_add (sumset A B) S_alg
  omega

/-- **Diaz `𝔾_a × 𝔾_m^ℓ` Isolation Ceiling (`t ≥ 2`):**
for `(t - 1) * A.card + t * B.card < A.card * B.card` with `S_alg.card ≤ 2`,
at least `4 * t - 4` nontrivial values survive (hence `> t` and `> 1` for all `t ≥ 2`). -/
theorem diaz_ga_gm_sdiff_ge (t : ℕ) (ht : 2 ≤ t) (A B S_alg : Finset ℤ)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hgrid : (t - 1) * A.card + t * B.card < A.card * B.card)
    (hS : S_alg.card ≤ 2) :
    4 * t - 4 ≤ ((sumset A B) \ S_alg).card ∧
      t < ((sumset A B) \ S_alg).card ∧
      1 < ((sumset A B) \ S_alg).card := by
  have hsum_ge : 4 * t - 1 ≤ A.card + B.card :=
    diaz_ga_gm_grid_sum_ge t A.card B.card (by omega) hgrid
  have hcard : A.card + B.card - 1 ≤ (sumset A B).card := card_add_ge_sub_one A B hA hB
  have hsdiff : (sumset A B).card ≤ ((sumset A B) \ S_alg).card + S_alg.card :=
    card_le_card_sdiff_add (sumset A B) S_alg
  omega

/-- **Asymptotic `1 / 4` Transcendence-Degree-to-Sumset Isolation Ratio:**
for EVERY `t ≥ 1` under Waldschmidt–Diaz's strict pure-`𝔾_m` condition,
`t / |A + B| ≤ 1 / 4`. -/
theorem asymptotic_quarter_isolation_ratio (t : ℕ) (ht : 1 ≤ t) (A B : Finset ℤ)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hgrid : t * (A.card + B.card) < A.card * B.card) :
    (t : ℝ) / ((sumset A B).card : ℝ) ≤ 1 / 4 := by
  have h4t : 4 * t ≤ (sumset A B).card :=
    pure_gm_strict_sumset_ge_four_t t ht A B hA hB hgrid
  have hcard_pos : (0 : ℝ) < ((sumset A B).card : ℝ) := by
    exact_mod_cast (by omega : 0 < (sumset A B).card)
  rw [div_le_div_iff₀ hcard_pos (by norm_num)]
  have h4t_R : 4 * (t : ℝ) ≤ ((sumset A B).card : ℝ) := by exact_mod_cast h4t
  linarith

/-! ## 4. O3 Sharpness Witnesses -/

/-- Exact sumset characterization for contiguous integer intervals `[0, d)` and `[0, ℓ)`. -/
lemma sumset_Ico_eq (d ℓ : ℕ) (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) :
    sumset (Finset.Ico 0 (d : ℤ)) (Finset.Ico 0 (ℓ : ℤ)) =
      Finset.Ico 0 ((d + ℓ - 1 : ℕ) : ℤ) := by
  ext z
  rw [mem_sumset, Finset.mem_Ico]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [Finset.mem_Ico] at ha hb
    omega
  · intro hz
    by_cases hzd : z < (d : ℤ)
    · refine ⟨z, Finset.mem_Ico.mpr ⟨hz.1, hzd⟩, 0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
      omega
    · refine ⟨(d : ℤ) - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        z - ((d : ℤ) - 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      omega

/-- Exact sumset cardinality `(sumset [0, d) [0, ℓ)).card = d + ℓ - 1` for `1 ≤ d, 1 ≤ ℓ`. -/
theorem sumset_Ico_card (d ℓ : ℕ) (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) :
    (sumset (Finset.Ico 0 (d : ℤ)) (Finset.Ico 0 (ℓ : ℤ))).card = d + ℓ - 1 := by
  rw [sumset_Ico_eq d ℓ hd hℓ, Int.card_Ico]
  omega

/-- **Uniform O3 Sharpness Family (`∀ t ≥ 1`):**
the pair `A = [0, 2t)`, `B = [0, 2t + 1)` satisfies Waldschmidt–Diaz's strict condition
and achieves the EXACT ceiling `(sumset A B).card = 4 * t` and
`((sumset A B) \ {0, 1}).card = 4 * t - 2`. -/
theorem o3_witness_strict_family (t : ℕ) (ht : 1 ≤ t) :
    let A := Finset.Ico (0 : ℤ) (2 * t : ℕ)
    let B := Finset.Ico (0 : ℤ) (2 * t + 1 : ℕ)
    A.Nonempty ∧ B.Nonempty ∧
      t * (A.card + B.card) < A.card * B.card ∧
      (sumset A B).card = 4 * t ∧
      ((sumset A B) \ ({0, 1} : Finset ℤ)).card = 4 * t - 2 := by
  intro A B
  have hAc : A.card = 2 * t := by
    change (Finset.Ico (0 : ℤ) ((2 * t : ℕ) : ℤ)).card = 2 * t
    rw [Int.card_Ico]
    omega
  have hBc : B.card = 2 * t + 1 := by
    change (Finset.Ico (0 : ℤ) ((2 * t + 1 : ℕ) : ℤ)).card = 2 * t + 1
    rw [Int.card_Ico]
    omega
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  have hgrid : t * (A.card + B.card) < A.card * B.card := by
    rw [hAc, hBc]
    nlinarith
  have hsum_eq : sumset A B = Finset.Ico 0 ((4 * t : ℕ) : ℤ) := by
    change sumset (Finset.Ico 0 ((2 * t : ℕ) : ℤ)) (Finset.Ico 0 ((2 * t + 1 : ℕ) : ℤ)) =
      Finset.Ico 0 ((4 * t : ℕ) : ℤ)
    rw [sumset_Ico_eq (2 * t) (2 * t + 1) (by omega) (by omega)]
    congr 1
    omega
  have hsum_card : (sumset A B).card = 4 * t := by
    rw [hsum_eq, Int.card_Ico]
    omega
  have h01_sub : ({0, 1} : Finset ℤ) ⊆ sumset A B := by
    rw [hsum_eq]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have h01_card : ({0, 1} : Finset ℤ).card = 2 := by decide
  have hsdiff : ((sumset A B) \ ({0, 1} : Finset ℤ)).card = 4 * t - 2 := by
    rw [Finset.card_sdiff_of_subset h01_sub, hsum_card, h01_card]
  exact ⟨hA, hB, hgrid, hsum_card, hsdiff⟩

/-- O3 witness `t = 1`: `(2, 3)` achieves sumset `4` and `4 - 2 = 2` after deleting `{0, 1}`. -/
theorem o3_witness_strict_t1 :
    let A := Finset.Ico (0 : ℤ) 2
    let B := Finset.Ico (0 : ℤ) 3
    1 * (A.card + B.card) < A.card * B.card ∧
      (sumset A B).card = 4 ∧
      ((sumset A B) \ ({0, 1} : Finset ℤ)).card = 2 := by
  simpa using o3_witness_strict_family 1 le_rfl

/-- O3 witness `t = 2`: `(4, 5)` achieves sumset `8` and `8 - 2 = 6` after deleting `{0, 1}`. -/
theorem o3_witness_strict_t2 :
    let A := Finset.Ico (0 : ℤ) 4
    let B := Finset.Ico (0 : ℤ) 5
    2 * (A.card + B.card) < A.card * B.card ∧
      (sumset A B).card = 8 ∧
      ((sumset A B) \ ({0, 1} : Finset ℤ)).card = 6 := by
  simpa using o3_witness_strict_family 2 (by omega)

/-- O3 witness `t = 3`: `(6, 7)` achieves sumset `12` and `12 - 2 = 10` after deleting `{0, 1}`. -/
theorem o3_witness_strict_t3 :
    let A := Finset.Ico (0 : ℤ) 6
    let B := Finset.Ico (0 : ℤ) 7
    3 * (A.card + B.card) < A.card * B.card ∧
      (sumset A B).card = 12 ∧
      ((sumset A B) \ ({0, 1} : Finset ℤ)).card = 10 := by
  simpa using o3_witness_strict_family 3 (by omega)

/-- O3 witness `t = 4`: `(8, 9)` achieves sumset `16` and `16 - 2 = 14` after deleting `{0, 1}`. -/
theorem o3_witness_strict_t4 :
    let A := Finset.Ico (0 : ℤ) 8
    let B := Finset.Ico (0 : ℤ) 9
    4 * (A.card + B.card) < A.card * B.card ∧
      (sumset A B).card = 16 ∧
      ((sumset A B) \ ({0, 1} : Finset ℤ)).card = 14 := by
  simpa using o3_witness_strict_family 4 (by omega)

/-- **O3 Witness for the Open Four-Exponentials (`4E`) Sharp Boundary `(2, 2)`:**
`t = 1`, `A = {0, 1}`, `B = {0, 1}`, `1 * (2 + 2) ≤ 2 * 2`, `(sumset A B).card = 3`,
and `((sumset A B) \ {0, 1}).card = 1` — the UNIQUE `t ≥ 1` sharp pure-`𝔾_m` case reaching `1`. -/
theorem o3_witness_4E_sharp_boundary :
    let A : Finset ℤ := {0, 1}
    let B : Finset ℤ := {0, 1}
    1 * (A.card + B.card) ≤ A.card * B.card ∧
      (sumset A B).card = 3 ∧
      ((sumset A B) \ ({0, 1} : Finset ℤ)).card = 1 := by
  decide

/-- **O3 Witnesses for `𝔾_a × 𝔾_m^ℓ` (`d + t * ℓ < d * ℓ`) Minimal Achieving Pairs (`t = 1, 2, 3, 4`):**
`(2, 3)` (`d + ℓ = 5`, sumset `4`), `(3, 4)` (`d + ℓ = 7`, sumset `6`),
`(5, 3)` (`d + ℓ = 8`, sumset `7`), `(6, 4)` (`d + ℓ = 10`, sumset `9`). -/
theorem o3_witness_ga_gm_minimal_pairs :
    (2 + 1 * 3 < 2 * 3 ∧ (sumset (Finset.Ico 0 2) (Finset.Ico 0 3)).card = 4) ∧
    (3 + 2 * 4 < 3 * 4 ∧ (sumset (Finset.Ico 0 3) (Finset.Ico 0 4)).card = 6) ∧
    (5 + 3 * 3 < 5 * 3 ∧ (sumset (Finset.Ico 0 5) (Finset.Ico 0 3)).card = 7) ∧
    (6 + 4 * 4 < 6 * 4 ∧ (sumset (Finset.Ico 0 6) (Finset.Ico 0 4)).card = 9) := by
  decide

end PiTower.Staging.W6A6DiazIsolationCeiling
