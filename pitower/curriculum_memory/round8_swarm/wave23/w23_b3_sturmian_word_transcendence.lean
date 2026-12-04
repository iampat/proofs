import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import PiTower.Verified.Round8StammeringAndFibonacciWord

/-
Definitions, minimal-error denominator doubling gate, prefix periodicity,
non-eventual-periodicity, transcendence in all bases `b ≥ 2`, and O3 controls
for homogeneous Sturmian characteristic words across irrational slopes in `(0, 1)`.
-/

namespace PiTower.Staging.W23B3SturmianWordTranscendence

open PiTower.Round8StammeringAndFibonacciWord
  (digitSeries irrational_digitSeries_of_not_eventually_periodic transcendental_of_stammering_digits)

noncomputable section

/-- Homogeneous Sturmian characteristic word of slope `θ`. -/
noncomputable def sturmianWord (θ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (((n + 2 : ℕ) : ℝ) * θ) - Nat.floor (((n + 1 : ℕ) : ℝ) * θ)

/-- Nearest integer `⌊x + 1/2⌋` to a real number `x`. -/
noncomputable def nearestInt (x : ℝ) : ℤ :=
  Int.floor (x + 1 / 2)

/-- Signed distance `x - ⌊x + 1/2⌋ ∈ [-1/2, 1/2)` to the nearest integer. -/
noncomputable def signedErr (x : ℝ) : ℝ :=
  x - (nearestInt x : ℝ)

/-- Unsigned distance to the nearest integer `|x - ⌊x + 1/2⌋|`. -/
noncomputable def intDist (x : ℝ) : ℝ :=
  |signedErr x|

/-- `intDist x ≤ |x - m|` for every integer `m : ℤ`. -/
theorem intDist_le_abs_sub_int (x : ℝ) (m : ℤ) :
    intDist x ≤ |x - (m : ℝ)| := by
  unfold intDist signedErr
  have hlo : -((1 : ℝ) / 2) ≤ x - (nearestInt x : ℝ) := by
    have h := Int.floor_le (x + 1 / 2); dsimp [nearestInt]; linarith
  have hhi : x - (nearestInt x : ℝ) < 1 / 2 := by
    have h := Int.sub_one_lt_floor (x + 1 / 2); dsimp [nearestInt]; linarith
  by_cases hqm : nearestInt x = m
  · rw [hqm]
  · have h1 : (1 : ℝ) ≤ |((nearestInt x : ℝ) - (m : ℝ))| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hqm)
    have htri : |((nearestInt x : ℝ) - (m : ℝ))| - |x - (nearestInt x : ℝ)| ≤ |x - (m : ℝ)| := by
      have h := norm_sub_norm_le ((nearestInt x : ℝ) - (m : ℝ)) (-(x - (nearestInt x : ℝ)))
      simp only [Real.norm_eq_abs, abs_neg] at h
      have heq : (nearestInt x : ℝ) - (m : ℝ) - -(x - (nearestInt x : ℝ)) = x - (m : ℝ) := by ring
      rwa [heq] at h
    have habs_half : |x - (nearestInt x : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨hlo, hhi.le⟩
    linarith

/-- `intDist x = min (Int.fract x) (1 - Int.fract x)`. -/
theorem intDist_eq_min_fract (x : ℝ) :
    intDist x = min (Int.fract x) (1 - Int.fract x) := by
  unfold intDist signedErr nearestInt
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  have hx : x = (Int.floor x : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  by_cases hhalf : Int.fract x < 1 / 2
  · have hfl : Int.floor (x + 1 / 2) = Int.floor x :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hfl, show x - (Int.floor x : ℝ) = Int.fract x by linarith, abs_of_nonneg hf0,
      min_eq_left (by linarith)]
  · have hfl : Int.floor (x + 1 / 2) = Int.floor x + 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl, Int.cast_add, Int.cast_one,
      show x - ((Int.floor x : ℝ) + 1) = -(1 - Int.fract x) by linarith,
      abs_neg, abs_of_nonneg (by linarith), min_eq_right (by linarith)]

private lemma mul_irrational_ne_int {θ : ℝ} (hθ : Irrational θ) {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    (q : ℝ) * θ ≠ (m : ℝ) := by
  intro heq
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : θ = (((m : ℚ) / (q : ℚ) : ℚ) : ℝ) := by
    push_cast
    field_simp [hq_ne]
    linarith
  exact hθ ⟨(m : ℚ) / (q : ℚ), hrat.symm⟩

private lemma intDist_pos_of_irrational {θ : ℝ} (hθ : Irrational θ) {q : ℕ} (hq : 1 ≤ q) :
    0 < intDist ((q : ℝ) * θ) :=
  abs_pos.mpr (sub_ne_zero.mpr (mul_irrational_ne_int hθ hq _))

/-- Dirichlet pigeonhole: for irrational `θ` and `ε > 0`, some `q ≥ 1` has `intDist (q * θ) < ε`. -/
theorem exists_pos_intDist_lt {θ : ℝ} (hθ : Irrational θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 1 ≤ q ∧ intDist ((q : ℝ) * θ) < ε := by
  let _ := hθ
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (1 / ε))
  have hN1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left 1 _) hN_gt
  have hN_pos_nat : 0 < N := by exact_mod_cast (lt_trans zero_lt_one hN1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hdiv_lt : 1 / (N : ℝ) < ε := by
    have h1 : 1 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right 1 _) hN_gt
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp h1
    linarith
  let bucket : Fin (N + 1) → Fin N := fun j =>
    ⟨Nat.floor ((N : ℝ) * Int.fract ((j.val : ℝ) * θ)), by
      rw [Nat.floor_lt (mul_nonneg hN_pos.le (Int.fract_nonneg _))]
      calc (N : ℝ) * Int.fract ((j.val : ℝ) * θ) < (N : ℝ) * 1 :=
            mul_lt_mul_of_pos_left (Int.fract_lt_one _) hN_pos
        _ = (N : ℝ) := mul_one _⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨a, b, hab_ne, hbucket⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hord : ∃ i j : Fin (N + 1), i.val < j.val ∧ bucket i = bucket j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
    · exact ⟨a, b, hlt, hbucket⟩
    · exact ⟨b, a, hgt, hbucket.symm⟩
  obtain ⟨i, j, hij, hbij⟩ := hord
  let q : ℕ := j.val - i.val
  have hq1 : 1 ≤ q := by omega
  let m : ℤ := Int.floor ((j.val : ℝ) * θ) - Int.floor ((i.val : ℝ) * θ)
  have hdiff_eq : (q : ℝ) * θ - (m : ℝ) =
      Int.fract ((j.val : ℝ) * θ) - Int.fract ((i.val : ℝ) * θ) := by
    have hq_cast : (q : ℝ) = (j.val : ℝ) - (i.val : ℝ) := Nat.cast_sub hij.le
    have hj_eq := Int.floor_add_fract ((j.val : ℝ) * θ)
    have hi_eq := Int.floor_add_fract ((i.val : ℝ) * θ)
    dsimp [m]; push_cast; rw [hq_cast]; linarith
  have hfl_eq : Nat.floor ((N : ℝ) * Int.fract ((i.val : ℝ) * θ)) =
      Nat.floor ((N : ℝ) * Int.fract ((j.val : ℝ) * θ)) := congrArg Fin.val hbij
  set xi : ℝ := (N : ℝ) * Int.fract ((i.val : ℝ) * θ)
  set xj : ℝ := (N : ℝ) * Int.fract ((j.val : ℝ) * θ)
  have hxi0 : 0 ≤ xi := mul_nonneg hN_pos.le (Int.fract_nonneg _)
  have hxj0 : 0 ≤ xj := mul_nonneg hN_pos.le (Int.fract_nonneg _)
  have hi_lo := Nat.floor_le hxi0
  have hi_hi := Nat.lt_floor_add_one xi
  have hj_lo := Nat.floor_le hxj0
  have hj_hi := Nat.lt_floor_add_one xj
  rw [hfl_eq] at hi_lo hi_hi
  have habs_N : |xj - xi| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have habs_fract : |Int.fract ((j.val : ℝ) * θ) - Int.fract ((i.val : ℝ) * θ)| < 1 / (N : ℝ) := by
    rw [lt_div_iff₀ hN_pos]
    have hmul : |Int.fract ((j.val : ℝ) * θ) - Int.fract ((i.val : ℝ) * θ)| * (N : ℝ) = |xj - xi| := by
      calc |Int.fract ((j.val : ℝ) * θ) - Int.fract ((i.val : ℝ) * θ)| * (N : ℝ)
          = |Int.fract ((j.val : ℝ) * θ) - Int.fract ((i.val : ℝ) * θ)| * |(N : ℝ)| := by
              rw [abs_of_pos hN_pos]
        _ = |(Int.fract ((j.val : ℝ) * θ) - Int.fract ((i.val : ℝ) * θ)) * (N : ℝ)| :=
              (abs_mul _ _).symm
        _ = |xj - xi| := by congr 1; dsimp [xi, xj]; ring
    linarith
  refine ⟨q, hq1, ?_⟩
  calc intDist ((q : ℝ) * θ) ≤ |(q : ℝ) * θ - (m : ℝ)| := intDist_le_abs_sub_int _ m
    _ = |Int.fract ((j.val : ℝ) * θ) - Int.fract ((i.val : ℝ) * θ)| := by rw [hdiff_eq]
    _ < 1 / (N : ℝ) := habs_fract
    _ < ε := hdiv_lt

private noncomputable def bestDenomAux (θ : ℝ) (hθ : Irrational θ) : ℕ → {q : ℕ // 1 ≤ q}
  | 0 => ⟨1, le_rfl⟩
  | k + 1 => by
    classical
    let prev := bestDenomAux θ hθ k
    have hex := exists_pos_intDist_lt hθ (intDist_pos_of_irrational hθ prev.2)
    exact ⟨Nat.find hex, (Nat.find_spec hex).1⟩

/-- Sequence of greedy minimal-error denominators starting at `q_0 = 1`. -/
noncomputable def bestDenomSeq (θ : ℝ) (hθ : Irrational θ) (k : ℕ) : ℕ :=
  (bestDenomAux θ hθ k).1

/-- Every minimal-error denominator is at least `1`. -/
theorem bestDenomSeq_one_le {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    1 ≤ bestDenomSeq θ hθ k :=
  (bestDenomAux θ hθ k).2

private lemma bestDenomSeq_zero {θ : ℝ} (hθ : Irrational θ) :
    bestDenomSeq θ hθ 0 = 1 := rfl

private lemma bestDenomSeq_spec {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    1 ≤ bestDenomSeq θ hθ (k + 1) ∧
      intDist ((bestDenomSeq θ hθ (k + 1) : ℝ) * θ) < intDist ((bestDenomSeq θ hθ k : ℝ) * θ) := by
  classical
  simpa [bestDenomSeq, bestDenomAux] using
    Nat.find_spec (exists_pos_intDist_lt hθ (intDist_pos_of_irrational hθ (bestDenomAux θ hθ k).2))

private lemma bestDenomSeq_min {θ : ℝ} (hθ : Irrational θ) (k m : ℕ)
    (hm1 : 1 ≤ m) (hmlt : m < bestDenomSeq θ hθ (k + 1)) :
    intDist ((bestDenomSeq θ hθ k : ℝ) * θ) ≤ intDist ((m : ℝ) * θ) := by
  classical
  by_contra hlt
  push Not at hlt
  have hmin := Nat.find_min
    (exists_pos_intDist_lt hθ (intDist_pos_of_irrational hθ (bestDenomAux θ hθ k).2)) hmlt
  exact hmin ⟨hm1, hlt⟩

private lemma bestDenomSeq_min_le {θ : ℝ} (hθ : Irrational θ) :
    ∀ (k m : ℕ), 1 ≤ m → m ≤ bestDenomSeq θ hθ k →
      intDist ((bestDenomSeq θ hθ k : ℝ) * θ) ≤ intDist ((m : ℝ) * θ)
  | 0, m, _, hmle => by
    have hm_eq : m = 1 := by rw [bestDenomSeq_zero] at hmle; omega
    subst hm_eq
    rw [bestDenomSeq_zero]
  | k + 1, m, hm1, hmle => by
    rcases eq_or_lt_of_le hmle with rfl | hmlt
    · exact le_rfl
    · exact (bestDenomSeq_spec hθ k).2.le.trans (bestDenomSeq_min hθ k m hm1 hmlt)

/-- Strict monotonicity of `bestDenomSeq` (`1 = q_0 < q_1 < q_2 < ...`). -/
theorem bestDenomSeq_strictMono {θ : ℝ} (hθ : Irrational θ) :
    StrictMono (bestDenomSeq θ hθ) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  by_contra hge
  push Not at hge
  have hle := bestDenomSeq_min_le hθ k (bestDenomSeq θ hθ (k + 1)) (bestDenomSeq_spec hθ k).1 hge
  linarith [(bestDenomSeq_spec hθ k).2]

private lemma signedErr_mul_succ_neg {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    signedErr ((bestDenomSeq θ hθ k : ℝ) * θ) *
      signedErr ((bestDenomSeq θ hθ (k + 1) : ℝ) * θ) < 0 := by
  set q₀ := bestDenomSeq θ hθ k
  set q₁ := bestDenomSeq θ hθ (k + 1)
  have hlt : q₀ < q₁ := bestDenomSeq_strictMono hθ (Nat.lt_succ_self k)
  let r : ℕ := q₁ - q₀
  have hr1 : 1 ≤ r := by omega
  have hr_lt : r < q₁ := by have := bestDenomSeq_one_le hθ k; omega
  have hmin : intDist ((q₀ : ℝ) * θ) ≤ intDist ((r : ℝ) * θ) := bestDenomSeq_min hθ k r hr1 hr_lt
  set e₀ := signedErr ((q₀ : ℝ) * θ)
  set e₁ := signedErr ((q₁ : ℝ) * θ)
  have he₀_pos : 0 < |e₀| := intDist_pos_of_irrational hθ (bestDenomSeq_one_le hθ k)
  have he₁_pos : 0 < |e₁| := intDist_pos_of_irrational hθ (bestDenomSeq_one_le hθ (k + 1))
  have he₁_lt : |e₁| < |e₀| := (bestDenomSeq_spec hθ k).2
  have hdiff_ge : |e₀| ≤ |e₁ - e₀| := by
    let m : ℤ := nearestInt ((q₁ : ℝ) * θ) - nearestInt ((q₀ : ℝ) * θ)
    have hr_cast : (r : ℝ) = (q₁ : ℝ) - (q₀ : ℝ) := Nat.cast_sub hlt.le
    have heq : (r : ℝ) * θ - (m : ℝ) = e₁ - e₀ := by
      dsimp [e₀, e₁, signedErr, m]; push_cast; rw [hr_cast]; ring
    calc |e₀| = intDist ((q₀ : ℝ) * θ) := rfl
      _ ≤ intDist ((r : ℝ) * θ) := hmin
      _ ≤ |(r : ℝ) * θ - (m : ℝ)| := intDist_le_abs_sub_int _ m
      _ = |e₁ - e₀| := by rw [heq]
  by_contra hnonneg
  push Not at hnonneg
  have he₀_ne : e₀ ≠ 0 := abs_pos.mp he₀_pos
  have he₁_ne : e₁ ≠ 0 := abs_pos.mp he₁_pos
  rcases lt_or_gt_of_ne he₀_ne with he₀_neg | he₀_p <;>
    rcases lt_or_gt_of_ne he₁_ne with he₁_neg | he₁_p
  · rw [abs_of_neg he₀_neg, abs_of_neg he₁_neg] at he₁_lt
    rw [abs_of_neg he₀_neg, abs_of_pos (by linarith : 0 < e₁ - e₀)] at hdiff_ge
    linarith
  · nlinarith
  · nlinarith
  · rw [abs_of_pos he₀_p, abs_of_pos he₁_p] at he₁_lt
    rw [abs_of_pos he₀_p, abs_of_neg (by linarith : e₁ - e₀ < 0)] at hdiff_ge
    linarith

/-- Denominator doubling `2 * q_k ≤ q_{k+2}` (in fact `q_k + q_{k+1} ≤ q_{k+2}`) for all `k ≥ 0`. -/
theorem bestDenomSeq_doubling {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    2 * bestDenomSeq θ hθ k ≤ bestDenomSeq θ hθ (k + 2) := by
  set q₀ := bestDenomSeq θ hθ k
  set q₁ := bestDenomSeq θ hθ (k + 1)
  set q₂ := bestDenomSeq θ hθ (k + 2)
  have h01 : q₀ < q₁ := bestDenomSeq_strictMono hθ (Nat.lt_succ_self k)
  have h12 : q₁ < q₂ := bestDenomSeq_strictMono hθ (Nat.lt_succ_self (k + 1))
  let d : ℕ := q₂ - q₀
  have hd1 : 1 ≤ d := by omega
  set e₀ := signedErr ((q₀ : ℝ) * θ)
  set e₁ := signedErr ((q₁ : ℝ) * θ)
  set e₂ := signedErr ((q₂ : ℝ) * θ)
  have hs01 : e₀ * e₁ < 0 := signedErr_mul_succ_neg hθ k
  have hs12 : e₁ * e₂ < 0 := signedErr_mul_succ_neg hθ (k + 1)
  have he₂_lt : |e₂| < |e₀| := (bestDenomSeq_spec hθ (k + 1)).2.trans (bestDenomSeq_spec hθ k).2
  have hsame : 0 < e₀ * e₂ := by
    have he₁_ne : e₁ ≠ 0 := fun h => by simp [h] at hs01
    rcases lt_or_gt_of_ne he₁_ne with he₁_neg | he₁_pos
    · have : 0 < e₀ := by nlinarith
      have : 0 < e₂ := by nlinarith
      nlinarith
    · have : e₀ < 0 := by nlinarith
      have : e₂ < 0 := by nlinarith
      nlinarith
  have hdiff_lt : |e₂ - e₀| < |e₀| := by
    have he₀_ne : e₀ ≠ 0 := fun h => by simp [h] at hs01
    have he₂_ne : e₂ ≠ 0 := fun h => by simp [h] at hs12
    rcases lt_or_gt_of_ne he₀_ne with he₀_neg | he₀_p <;>
      rcases lt_or_gt_of_ne he₂_ne with he₂_neg | he₂_p
    · rw [abs_of_neg he₀_neg, abs_of_neg he₂_neg] at he₂_lt
      rw [abs_of_neg he₀_neg, abs_of_pos (by linarith : 0 < e₂ - e₀)]
      linarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · rw [abs_of_pos he₀_p, abs_of_pos he₂_p] at he₂_lt
      rw [abs_of_pos he₀_p, abs_of_neg (by linarith : e₂ - e₀ < 0)]
      linarith
  have hd_dist : intDist ((d : ℝ) * θ) < intDist ((q₀ : ℝ) * θ) := by
    let m : ℤ := nearestInt ((q₂ : ℝ) * θ) - nearestInt ((q₀ : ℝ) * θ)
    have hd_cast : (d : ℝ) = (q₂ : ℝ) - (q₀ : ℝ) := Nat.cast_sub (h01.trans h12).le
    have heq : (d : ℝ) * θ - (m : ℝ) = e₂ - e₀ := by
      dsimp [e₀, e₂, signedErr, m]; push_cast; rw [hd_cast]; ring
    calc intDist ((d : ℝ) * θ) ≤ |(d : ℝ) * θ - (m : ℝ)| := intDist_le_abs_sub_int _ m
      _ = |e₂ - e₀| := by rw [heq]
      _ < |e₀| := hdiff_lt
  have hq₁_le_d : q₁ ≤ d := by
    by_contra hlt_d
    push Not at hlt_d
    exact not_le_of_gt hd_dist (bestDenomSeq_min hθ k d hd1 hlt_d)
  omega

/-- Consecutive pair ratio: at least one of `j = k` or `j = k + 1` satisfies `4 * q_j ≤ 3 * q_{j+1}`. -/
theorem exists_step_ratio_four_thirds {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    4 * bestDenomSeq θ hθ k ≤ 3 * bestDenomSeq θ hθ (k + 1) ∨
      4 * bestDenomSeq θ hθ (k + 1) ≤ 3 * bestDenomSeq θ hθ (k + 2) := by
  have hdouble := bestDenomSeq_doubling hθ k
  have hpos := bestDenomSeq_one_le hθ k
  omega

/-- Prefix periodicity of `sturmianWord` up to `q_{k+1} - 2`. -/
theorem sturmianWord_period_of_best_denom {θ : ℝ} (hθ0 : 0 < θ) (hθ : Irrational θ)
    (k i : ℕ) (hi : i + 2 < bestDenomSeq θ hθ (k + 1)) :
    sturmianWord θ (i + bestDenomSeq θ hθ k) = sturmianWord θ i := by
  set q₀ := bestDenomSeq θ hθ k
  set q₁ := bestDenomSeq θ hθ (k + 1)
  have hq₀_pos : 1 ≤ q₀ := bestDenomSeq_one_le hθ k
  have hfloor_shift : ∀ m : ℕ, 1 ≤ m → m < q₁ →
      (Int.floor (((m + q₀ : ℕ) : ℝ) * θ) : ℤ) =
        Int.floor ((m : ℝ) * θ) + nearestInt ((q₀ : ℝ) * θ) := by
    intro m hm1 hm_lt
    set e₀ := signedErr ((q₀ : ℝ) * θ)
    have hle_min : |e₀| ≤ min (Int.fract ((m : ℝ) * θ)) (1 - Int.fract ((m : ℝ) * θ)) := by
      rw [← intDist_eq_min_fract]
      exact bestDenomSeq_min hθ k m hm1 hm_lt
    have hle1 : |e₀| ≤ Int.fract ((m : ℝ) * θ) := hle_min.trans (min_le_left _ _)
    have hle2 : |e₀| ≤ 1 - Int.fract ((m : ℝ) * θ) := hle_min.trans (min_le_right _ _)
    have hge0 : 0 ≤ Int.fract ((m : ℝ) * θ) + e₀ := by linarith [neg_abs_le e₀]
    have hle_one : Int.fract ((m : ℝ) * θ) + e₀ ≤ 1 := by linarith [le_abs_self e₀]
    have hdecomp : ((m + q₀ : ℕ) : ℝ) * θ =
        ((Int.floor ((m : ℝ) * θ) + nearestInt ((q₀ : ℝ) * θ) : ℤ) : ℝ) +
          (Int.fract ((m : ℝ) * θ) + e₀) := by
      have hm_eq := Int.floor_add_fract ((m : ℝ) * θ)
      dsimp [e₀, signedErr]; push_cast; linarith
    have hlt_one : Int.fract ((m : ℝ) * θ) + e₀ < 1 := by
      refine lt_of_le_of_ne hle_one fun heq1 => ?_
      apply mul_irrational_ne_int hθ (q := m + q₀) (by omega)
        (Int.floor ((m : ℝ) * θ) + nearestInt ((q₀ : ℝ) * θ) + 1)
      rw [hdecomp, heq1]; push_cast; ring
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have h1 := hfloor_shift (i + 1) (by omega) (by omega)
  have h2 := hfloor_shift (i + 2) (by omega) (by omega)
  have hn1 : 0 ≤ (((i + 1 : ℕ) : ℝ) * θ) := by positivity
  have hn2 : 0 ≤ (((i + 2 : ℕ) : ℝ) * θ) := by positivity
  have hn1q : 0 ≤ (((i + 1 + q₀ : ℕ) : ℝ) * θ) := by positivity
  have hn2q : 0 ≤ (((i + 2 + q₀ : ℕ) : ℝ) * θ) := by positivity
  have hc1 := Int.natCast_floor_eq_floor hn1
  have hc2 := Int.natCast_floor_eq_floor hn2
  have hc1q := Int.natCast_floor_eq_floor hn1q
  have hc2q := Int.natCast_floor_eq_floor hn2q
  unfold sturmianWord
  rw [show i + q₀ + 2 = i + 2 + q₀ by omega, show i + q₀ + 1 = i + 1 + q₀ by omega]
  omega

/-- Sturmian word digit bound `sturmianWord θ n < 2` for `0 ≤ θ < 1`. -/
theorem sturmianWord_lt_two {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (n : ℕ) :
    sturmianWord θ n < 2 := by
  let _ := hθ0
  unfold sturmianWord
  have hlt : ((n + 2 : ℕ) : ℝ) * θ < ((Nat.floor (((n + 1 : ℕ) : ℝ) * θ) + 2 : ℕ) : ℝ) := by
    have hfl : ((n + 1 : ℕ) : ℝ) * θ < (Nat.floor (((n + 1 : ℕ) : ℝ) * θ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    push_cast at hfl ⊢
    linarith
  have hle : Nat.floor (((n + 2 : ℕ) : ℝ) * θ) < Nat.floor (((n + 1 : ℕ) : ℝ) * θ) + 2 :=
    (Nat.floor_lt (by positivity)).mpr hlt
  omega

/-- Telescoping prefix sum of `sturmianWord θ` on `[0, N)`. -/
theorem sum_sturmianWord_range {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, sturmianWord θ k = Nat.floor (((N + 1 : ℕ) : ℝ) * θ) := by
  induction N with
  | zero => simp [Nat.floor_eq_zero.mpr hθ1]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, sturmianWord, show n + 1 + 1 = n + 2 by omega]
    have hmono : Nat.floor (((n + 1 : ℕ) : ℝ) * θ) ≤ Nat.floor (((n + 2 : ℕ) : ℝ) * θ) :=
      Nat.floor_mono (by push_cast; linarith)
    omega

/-- O3 rational-slope control: `sturmianWord (1 / 2)` is `2`-periodic and its base-`2` digit series equals `2 / 3`. -/
theorem o3_sturmian_half_periodic_and_rational :
    (∀ n : ℕ, sturmianWord (1 / 2) (n + 2) = sturmianWord (1 / 2) n) ∧
    digitSeries 2 (sturmianWord (1 / 2)) = 2 / 3 := by
  have h2 : ∀ k : ℕ, sturmianWord (1 / 2) (2 * k) = 1 ∧ sturmianWord (1 / 2) (2 * k + 1) = 0 := by
    intro k
    have hf1 : Nat.floor (((2 * k + 1 : ℕ) : ℝ) * (1 / 2)) = k :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hf2 : Nat.floor (((2 * k + 2 : ℕ) : ℝ) * (1 / 2)) = k + 1 := by
      rw [show ((2 * k + 2 : ℕ) : ℝ) * (1 / 2) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    have hf3 : Nat.floor (((2 * k + 3 : ℕ) : ℝ) * (1 / 2)) = k + 1 :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    refine ⟨?_, ?_⟩
    · unfold sturmianWord; rw [hf2, hf1]; omega
    · unfold sturmianWord
      rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega, hf3, hf2]
      omega
  refine ⟨fun n => ?_, ?_⟩
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show 2 * k + 2 = 2 * (k + 1) by ring, (h2 (k + 1)).1, (h2 k).1]
    · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, (h2 (k + 1)).2, (h2 k).2]
  · let g : ℕ → ℝ := fun n => (sturmianWord (1 / 2) n : ℝ) / (2 : ℝ) ^ (n + 1)
    have hsum : Summable g := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      have hb : (sturmianWord (1 / 2) n : ℝ) ≤ 2 := by
        exact_mod_cast (sturmianWord_lt_two (θ := 1 / 2) (by norm_num) (by norm_num) n).le
      calc (sturmianWord (1 / 2) n : ℝ) / (2 : ℝ) ^ (n + 1)
          ≤ 2 / (2 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right hb (by positivity)
        _ = ((1 : ℝ) / 2) ^ n := by rw [one_div, inv_pow, pow_succ]; field_simp
    have heven : Summable (fun k : ℕ => g (2 * k)) :=
      hsum.comp_injective (mul_right_injective₀ (by decide : 2 ≠ 0))
    have hodd : Summable (fun k : ℕ => g (2 * k + 1)) :=
      hsum.comp_injective (fun a b hab => by omega)
    change (∑' n : ℕ, g n) = 2 / 3
    rw [← tsum_even_add_odd heven hodd]
    have hev_eq : (fun k : ℕ => g (2 * k)) = fun k : ℕ => ((1 : ℝ) / 2) * ((1 : ℝ) / 4) ^ k := by
      funext k; dsimp only [g]; rw [(h2 k).1, Nat.cast_one, pow_add, pow_one, pow_mul, div_pow, one_pow]; norm_num
    have hod_eq : (fun k : ℕ => g (2 * k + 1)) = fun _ : ℕ => (0 : ℝ) := by
      funext k; dsimp only [g]; rw [(h2 k).2, Nat.cast_zero, zero_div]
    rw [hev_eq, hod_eq, tsum_zero, add_zero, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

/-- O3 irrational-slope prefix check: `sturmianWord (√2 - 1)` begins `[0, 1, 0]`. -/
theorem o3_sturmian_sqrt_two_minus_one_prefix :
    sturmianWord (Real.sqrt 2 - 1) 0 = 0 ∧
    sturmianWord (Real.sqrt 2 - 1) 1 = 1 ∧
    sturmianWord (Real.sqrt 2 - 1) 2 = 0 := by
  have hlo : (1414 : ℝ) / 1000 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 < (1415 : ℝ) / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set θ : ℝ := Real.sqrt 2 - 1
  have hf1 : Nat.floor (((1 : ℕ) : ℝ) * θ) = 0 :=
    (Nat.floor_eq_iff (by push_cast; dsimp [θ]; linarith)).mpr ⟨by push_cast; dsimp [θ]; linarith, by push_cast; dsimp [θ]; linarith⟩
  have hf2 : Nat.floor (((2 : ℕ) : ℝ) * θ) = 0 :=
    (Nat.floor_eq_iff (by push_cast; dsimp [θ]; linarith)).mpr ⟨by push_cast; dsimp [θ]; linarith, by push_cast; dsimp [θ]; linarith⟩
  have hf3 : Nat.floor (((3 : ℕ) : ℝ) * θ) = 1 :=
    (Nat.floor_eq_iff (by push_cast; dsimp [θ]; linarith)).mpr ⟨by push_cast; dsimp [θ]; linarith, by push_cast; dsimp [θ]; linarith⟩
  have hf4 : Nat.floor (((4 : ℕ) : ℝ) * θ) = 1 :=
    (Nat.floor_eq_iff (by push_cast; dsimp [θ]; linarith)).mpr ⟨by push_cast; dsimp [θ]; linarith, by push_cast; dsimp [θ]; linarith⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sturmianWord]
  · rw [show (0 + 2 : ℕ) = 2 from rfl, show (0 + 1 : ℕ) = 1 from rfl, hf2, hf1]
  · rw [show (1 + 2 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl, hf3, hf2]
  · rw [show (2 + 2 : ℕ) = 4 from rfl, show (2 + 1 : ℕ) = 3 from rfl, hf4, hf3]

/-- Existence of a strictly increasing minimal-error denominator sequence with doubling every
two steps and prefix periodicity of `sturmianWord θ` up to `q (k + 1) - 2`. -/
theorem exists_bestDenomSeq_doubling_and_period :
    ∀ θ : ℝ, 0 < θ → θ < 1 → Irrational θ →
      ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ k : ℕ, 1 ≤ q k) ∧
        (∀ k : ℕ, 2 * q k ≤ q (k + 2)) ∧
        (∀ k i : ℕ, i + 2 < q (k + 1) → sturmianWord θ (i + q k) = sturmianWord θ i) := by
  intro θ hθ0 _ hθ
  exact ⟨bestDenomSeq θ hθ, bestDenomSeq_strictMono hθ, bestDenomSeq_one_le hθ,
    bestDenomSeq_doubling hθ, sturmianWord_period_of_best_denom hθ0 hθ⟩

/-- Non-eventual-periodicity of the Sturmian characteristic word for irrational slope `θ ∈ (0, 1)`. -/
theorem not_eventually_periodic_sturmianWord :
    ∀ θ : ℝ, 0 < θ → θ < 1 → Irrational θ →
      ¬ ∃ p N : ℕ, 1 ≤ p ∧ ∀ n : ℕ, N ≤ n → sturmianWord θ (n + p) = sturmianWord θ n := by
  intro θ hθ0 hθ1 hθ ⟨p, N, hp, hper⟩
  let S : ℕ := ∑ j ∈ Finset.range p, sturmianWord θ (N + j)
  have hsum_blocks : ∀ m : ℕ,
      ∑ k ∈ Finset.range (N + m * p), sturmianWord θ k =
        ∑ k ∈ Finset.range N, sturmianWord θ k + m * S := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : ∑ k ∈ Finset.range (N + (m + 1) * p), sturmianWord θ k =
          ∑ k ∈ Finset.range (N + m * p), sturmianWord θ k +
            ∑ j ∈ Finset.range p, sturmianWord θ (N + m * p + j) := by
        rw [show N + (m + 1) * p = (N + m * p) + p by ring, Finset.sum_range_add]
      have hshift_block : ∀ m' : ℕ,
          ∑ j ∈ Finset.range p, sturmianWord θ (N + m' * p + j) = S := by
        intro m'
        induction m' with
        | zero => simp [S]
        | succ m' ihm' =>
          rw [← ihm']
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show N + (m' + 1) * p + j = (N + m' * p + j) + p by ring]
          exact hper (N + m' * p + j) (by omega)
      rw [hsplit, ih, hshift_block m]
      ring
  have hbound : ∀ m : ℕ, |(m : ℝ) * ((p : ℝ) * θ - (S : ℝ))| < 1 := by
    intro m
    have hm_eq := hsum_blocks m
    rw [sum_sturmianWord_range hθ0.le hθ1 (N + m * p),
      sum_sturmianWord_range hθ0.le hθ1 N] at hm_eq
    have hfl1_lo : (((N + m * p + 1 : ℕ) : ℝ) * θ) - 1 <
        (Nat.floor (((N + m * p + 1 : ℕ) : ℝ) * θ) : ℝ) := by
      have := Nat.lt_floor_add_one (((N + m * p + 1 : ℕ) : ℝ) * θ)
      linarith
    have hfl1_hi : (Nat.floor (((N + m * p + 1 : ℕ) : ℝ) * θ) : ℝ) ≤
        ((N + m * p + 1 : ℕ) : ℝ) * θ :=
      Nat.floor_le (by positivity)
    have hfl0_lo : (((N + 1 : ℕ) : ℝ) * θ) - 1 <
        (Nat.floor (((N + 1 : ℕ) : ℝ) * θ) : ℝ) := by
      have := Nat.lt_floor_add_one (((N + 1 : ℕ) : ℝ) * θ)
      linarith
    have hfl0_hi : (Nat.floor (((N + 1 : ℕ) : ℝ) * θ) : ℝ) ≤
        ((N + 1 : ℕ) : ℝ) * θ :=
      Nat.floor_le (by positivity)
    have hm_cast : (Nat.floor (((N + m * p + 1 : ℕ) : ℝ) * θ) : ℝ) =
        (Nat.floor (((N + 1 : ℕ) : ℝ) * θ) : ℝ) + (m : ℝ) * (S : ℝ) := by
      exact_mod_cast hm_eq
    have hdiff_cast : ((N + m * p + 1 : ℕ) : ℝ) * θ - ((N + 1 : ℕ) : ℝ) * θ =
        (m : ℝ) * (p : ℝ) * θ := by
      push_cast; ring
    have hlt_abs : |(m : ℝ) * (p : ℝ) * θ - (m : ℝ) * (S : ℝ)| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    simpa [mul_sub, mul_assoc] using hlt_abs
  have hzero : (p : ℝ) * θ - (S : ℝ) = 0 := by
    by_contra hne
    have hd_pos : 0 < |(p : ℝ) * θ - (S : ℝ)| := abs_pos.mpr hne
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / |(p : ℝ) * θ - (S : ℝ)|)
    have hm_mul : 1 < (m : ℝ) * |(p : ℝ) * θ - (S : ℝ)| := by
      have := (div_lt_iff₀ hd_pos).mp hm_gt
      linarith
    have habs_mul : (m : ℝ) * |(p : ℝ) * θ - (S : ℝ)| = |(m : ℝ) * ((p : ℝ) * θ - (S : ℝ))| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
    linarith [hbound m]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : θ = (((S : ℚ) / (p : ℚ) : ℚ) : ℝ) := by
    push_cast
    field_simp [hp_ne]
    linarith
  exact hθ ⟨(S : ℚ) / (p : ℚ), hrat.symm⟩

/-- Transcendence of the base-`b` digit series of any Sturmian characteristic word
`sturmianWord θ` with irrational slope `θ ∈ (0, 1)`, in every integer base `b ≥ 2`. -/
theorem transcendental_sturmian_word_all_bases :
    ∀ b : ℕ, 2 ≤ b → ∀ θ : ℝ, 0 < θ → θ < 1 → Irrational θ →
      Transcendental ℚ (digitSeries b (sturmianWord θ)) := by
  intro b hb θ hθ0 hθ1 hθ
  have hdig : ∀ n : ℕ, sturmianWord θ n < b := fun n =>
    (sturmianWord_lt_two hθ0.le hθ1 n).trans_le hb
  have hirr : Irrational (digitSeries b (sturmianWord θ)) :=
    irrational_digitSeries_of_not_eventually_periodic
      b hb (sturmianWord θ) hdig (not_eventually_periodic_sturmianWord θ hθ0 hθ1 hθ)
  refine transcendental_of_stammering_digits
    b hb (sturmianWord θ) hdig hirr (1 / 5) (by norm_num) ?_
  intro N
  set q := bestDenomSeq θ hθ
  have hmono : StrictMono q := bestDenomSeq_strictMono hθ
  let k : ℕ := max 15 N
  have hk_le : max 15 N ≤ q k := hmono.id_le k
  obtain ⟨j, hj_ge, hj_ratio⟩ : ∃ j : ℕ, max 15 N ≤ q j ∧ 4 * q j ≤ 3 * q (j + 1) := by
    rcases exists_step_ratio_four_thirds hθ k with hleft | hright
    · exact ⟨k, hk_le, hleft⟩
    · exact ⟨k + 1, hk_le.trans (hmono (Nat.lt_succ_self k)).le, hright⟩
  have hq_lt : q j < q (j + 1) := hmono (Nat.lt_succ_self j)
  have hq_ge15 : 15 ≤ q j := (le_max_left 15 N).trans hj_ge
  have hN_le_qj : N ≤ q j := (le_max_right 15 N).trans hj_ge
  refine ⟨0, q j, q j + q (j + 1) - 2, by omega, by omega, ?_, ?_⟩
  · intro i _ hi
    exact sturmianWord_period_of_best_denom hθ0 hθ j i (by change i + 2 < q (j + 1); omega)
  · have hcast : ((q j + q (j + 1) - 2 : ℕ) : ℝ) = (q j : ℝ) + (q (j + 1) : ℝ) - 2 := by
      have h2 : 2 ≤ q j + q (j + 1) := by omega
      rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_ofNat]
    have h15 : (15 : ℝ) ≤ (q j : ℝ) := by exact_mod_cast hq_ge15
    have hrat : (4 : ℝ) * (q j : ℝ) ≤ 3 * (q (j + 1) : ℝ) := by exact_mod_cast hj_ratio
    rw [hcast, Nat.cast_zero]
    linarith

end

end PiTower.Staging.W23B3SturmianWordTranscendence
