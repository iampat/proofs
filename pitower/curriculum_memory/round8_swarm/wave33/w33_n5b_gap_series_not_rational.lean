import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

/-
Round 8 Strike 6, Wave 33a leaf W33-N5b:
Power-diagonal affine Mahler system identities and non-rationality of `eulerGap`
and rational linear combinations of `gapSeries`.
-/

namespace PiTower.Staging.W33N5bGapSeriesNotRational

/-- The power-diagonal affine Mahler system `f_i(z) = c^{e_i} f_i(z^d) + b_i(z)`. -/
def MahlerSys {r : ℕ} (d : ℕ) (hd : d ≠ 0) (c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ)
    (f : Fin r → PowerSeries ℚ) : Prop :=
  ∀ i, f i = PowerSeries.C ((c : ℚ) ^ e i) * (f i).expand d hd + ((b i : Polynomial ℚ) : PowerSeries ℚ)

open Classical in
/-- `g_k(z) = ∑_n d^{k n} z^{d^n} = (z d/dz)^k ∑_n z^{d^n}`; the coefficient of `z^n` is `n^k`
when `n` is a power of `d`. -/
noncomputable def eulerGap (d k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if ∃ j : ℕ, d ^ j = n then (n : ℚ) ^ k else 0

open Classical in
/-- `∑_n z^{m d^n}`. -/
noncomputable def gapSeries (d m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if ∃ j : ℕ, m * d ^ j = n then 1 else 0

private theorem coeff_eulerGap_of_exists {d k n : ℕ} (h : ∃ j : ℕ, d ^ j = n) :
    PowerSeries.coeff n (eulerGap d k) = (n : ℚ) ^ k := by
  unfold eulerGap
  rw [PowerSeries.coeff_mk, ite_eq_left h]

private theorem coeff_eulerGap_of_not_exists {d k n : ℕ} (h : ¬ ∃ j : ℕ, d ^ j = n) :
    PowerSeries.coeff n (eulerGap d k) = 0 := by
  unfold eulerGap
  rw [PowerSeries.coeff_mk, ite_eq_right h]

private theorem coeff_gapSeries_of_exists {d m n : ℕ} (h : ∃ j : ℕ, m * d ^ j = n) :
    PowerSeries.coeff n (gapSeries d m) = 1 := by
  unfold gapSeries
  rw [PowerSeries.coeff_mk, ite_eq_left h]

private theorem coeff_gapSeries_of_not_exists {d m n : ℕ} (h : ¬ ∃ j : ℕ, m * d ^ j = n) :
    PowerSeries.coeff n (gapSeries d m) = 0 := by
  unfold gapSeries
  rw [PowerSeries.coeff_mk, ite_eq_right h]

private theorem coeff_poly_mul_eq_leadingCoeff_mul (a : Polynomial ℚ) (f : PowerSeries ℚ)
    (M : ℕ) (hgap : ∀ t < a.natDegree, PowerSeries.coeff (M + a.natDegree - t) f = 0) :
    PowerSeries.coeff (M + a.natDegree) (((a : Polynomial ℚ) : PowerSeries ℚ) * f) =
      a.leadingCoeff * PowerSeries.coeff M f := by
  rw [PowerSeries.coeff_mul]
  simp_rw [Polynomial.coeff_coe]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.coeff i * PowerSeries.coeff j f)
    (M + a.natDegree)]
  have hsub :
      ∑ t ∈ Finset.range (a.natDegree + 1), a.coeff t * PowerSeries.coeff (M + a.natDegree - t) f =
        ∑ t ∈ Finset.range (M + a.natDegree + 1),
          a.coeff t * PowerSeries.coeff (M + a.natDegree - t) f := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro t _ ht
    have hlt : a.natDegree < t := by
      rw [Finset.mem_range] at ht
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  rw [← hsub, Finset.sum_range_succ]
  have hzero :
      ∑ t ∈ Finset.range a.natDegree, a.coeff t * PowerSeries.coeff (M + a.natDegree - t) f = 0 := by
    refine Finset.sum_eq_zero ?_
    intro t ht
    rw [hgap t (Finset.mem_range.mp ht), mul_zero]
  rw [hzero, zero_add, Nat.add_sub_cancel, Polynomial.coeff_natDegree]

private theorem gap_exp_inj {d : ℕ} (hd : 2 ≤ d) {r : ℕ} {m : Fin r → ℕ}
    (hm : ∀ i, ¬ d ∣ m i) (hinj : Function.Injective m)
    {i i' : Fin r} {j j' : ℕ} (h : m i * d ^ j = m i' * d ^ j') :
    i = i' ∧ j = j' := by
  have hd0 : 0 < d := by omega
  have hj : j = j' := by
    rcases Nat.lt_trichotomy j j' with hlt | rfl | hgt
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
      have hu0 : u ≠ 0 := by omega
      rw [hu, pow_add] at h
      have hmul : m i * d ^ j = (m i' * d ^ u) * d ^ j := by
        calc
          m i * d ^ j = m i' * (d ^ j * d ^ u) := h
          _ = (m i' * d ^ u) * d ^ j := by ring
      have heq : m i = m i' * d ^ u := Nat.eq_of_mul_eq_mul_right (pow_pos hd0 j) hmul
      exact absurd (heq ▸ dvd_mul_of_dvd_right (dvd_pow_self d hu0) (m i')) (hm i)
    · rfl
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hgt)
      have hu0 : u ≠ 0 := by omega
      rw [hu, pow_add] at h
      have hmul : (m i * d ^ u) * d ^ j' = m i' * d ^ j' := by
        calc
          (m i * d ^ u) * d ^ j' = m i * (d ^ j' * d ^ u) := by ring
          _ = m i' * d ^ j' := h
      have heq : m i * d ^ u = m i' := Nat.eq_of_mul_eq_mul_right (pow_pos hd0 j') hmul
      exact absurd (heq ▸ dvd_mul_of_dvd_right (dvd_pow_self d hu0) (m i)) (hm i')
  subst hj
  have hmeq : m i = m i' := Nat.eq_of_mul_eq_mul_right (pow_pos hd0 j) h
  exact ⟨hinj hmeq, rfl⟩

private theorem coeff_gap_sum_eq {d : ℕ} (hd : 2 ≤ d) {r : ℕ} {m : Fin r → ℕ}
    (hm : ∀ i, ¬ d ∣ m i) (hinj : Function.Injective m)
    (lam : Fin r → ℚ) (i₀ : Fin r) (J : ℕ) :
    PowerSeries.coeff (m i₀ * d ^ J) (∑ i, PowerSeries.C (lam i) * gapSeries d (m i)) = lam i₀ := by
  rw [map_sum]
  simp_rw [PowerSeries.coeff_C_mul]
  rw [Finset.sum_eq_single i₀]
  · rw [coeff_gapSeries_of_exists ⟨J, rfl⟩, mul_one]
  · intro i _ hne
    have hnot : ¬ ∃ j : ℕ, m i * d ^ j = m i₀ * d ^ J := by
      rintro ⟨j, hj⟩
      exact hne (gap_exp_inj hd hm hinj hj).1
    rw [coeff_gapSeries_of_not_exists hnot, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ i₀) hnot

private theorem coeff_gap_sum_eq_zero {d : ℕ} {r : ℕ} {m : Fin r → ℕ}
    (lam : Fin r → ℚ) {n : ℕ} (hno : ∀ i j, m i * d ^ j ≠ n) :
    PowerSeries.coeff n (∑ i, PowerSeries.C (lam i) * gapSeries d (m i)) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [PowerSeries.coeff_C_mul, coeff_gapSeries_of_not_exists (fun ⟨j, hj⟩ => hno i j hj), mul_zero]

private theorem gap_exp_lower_bound {d : ℕ} (hd : 2 ≤ d) {r : ℕ} {m : Fin r → ℕ}
    (hm : ∀ i, ¬ d ∣ m i) (i₀ i : Fin r) (K j : ℕ)
    (hgt : m i₀ * d ^ ((∑ t : Fin r, m t) + K) < m i * d ^ j) :
    m i₀ * d ^ ((∑ t : Fin r, m t) + K) + d ^ K ≤ m i * d ^ j := by
  set M0 : ℕ := ∑ t : Fin r, m t
  have hd0 : 0 < d := by omega
  have hm0_pos : 1 ≤ m i₀ := by
    by_contra hlt
    have hz : m i₀ = 0 := by omega
    exact hm i₀ (hz ▸ dvd_zero d)
  by_cases hj : M0 + K ≤ j
  · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hj
    have hgt' : m i₀ * d ^ (M0 + K) < (m i * d ^ u) * d ^ (M0 + K) := by
      calc
        m i₀ * d ^ (M0 + K) < m i * d ^ j := hgt
        _ = m i * d ^ (M0 + K + u) := by rw [hu]
        _ = (m i * d ^ u) * d ^ (M0 + K) := by rw [pow_add]; ring
    have hlt_mul : m i₀ < m i * d ^ u := Nat.lt_of_mul_lt_mul_right hgt'
    have hpow_le : d ^ K ≤ d ^ (M0 + K) := Nat.pow_le_pow_right hd0 (by omega)
    calc
      m i₀ * d ^ (M0 + K) + d ^ K ≤ m i₀ * d ^ (M0 + K) + d ^ (M0 + K) := Nat.add_le_add_left hpow_le _
      _ = (m i₀ + 1) * d ^ (M0 + K) := by ring
      _ ≤ (m i * d ^ u) * d ^ (M0 + K) := Nat.mul_le_mul_right _ hlt_mul
      _ = m i * d ^ (M0 + K + u) := by rw [pow_add]; ring
      _ = m i * d ^ j := by rw [hu]
  · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hj))
    have hgt' : (m i₀ * d ^ u) * d ^ j < m i * d ^ j := by
      calc
        (m i₀ * d ^ u) * d ^ j = m i₀ * d ^ (j + u) := by rw [pow_add]; ring
        _ = m i₀ * d ^ (M0 + K) := by rw [← hu]
        _ < m i * d ^ j := hgt
    have hlt_mul : m i₀ * d ^ u < m i := Nat.lt_of_mul_lt_mul_right hgt'
    have hpow_le_mul : d ^ u ≤ m i₀ * d ^ u := by
      calc
        d ^ u = 1 * d ^ u := (one_mul _).symm
        _ ≤ m i₀ * d ^ u := Nat.mul_le_mul_right _ hm0_pos
    have hmi_le : m i ≤ M0 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hu_lt_M0 : u < M0 := by
      calc
        u < 2 ^ u := Nat.lt_two_pow_self
        _ ≤ d ^ u := Nat.pow_le_pow_left hd u
        _ ≤ m i₀ * d ^ u := hpow_le_mul
        _ < m i := hlt_mul
        _ ≤ M0 := hmi_le
    have hK_le_j : K ≤ j := by omega
    have hpow_le : d ^ K ≤ d ^ j := Nat.pow_le_pow_right hd0 hK_le_j
    calc
      m i₀ * d ^ (M0 + K) + d ^ K = m i₀ * d ^ (j + u) + d ^ K := by rw [hu]
      _ = (m i₀ * d ^ u) * d ^ j + d ^ K := by rw [pow_add]; ring
      _ ≤ (m i₀ * d ^ u) * d ^ j + d ^ j := Nat.add_le_add_left hpow_le _
      _ = (m i₀ * d ^ u + 1) * d ^ j := by ring
      _ ≤ m i * d ^ j := Nat.mul_le_mul_right _ hlt_mul

/-- N5b.  The Euler family solves the system with `c = d`, `e_k = k`, `b_k = z`. -/
theorem eulerGap_mahlerSys (d : ℕ) (hd : 2 ≤ d) (m : ℕ) :
    MahlerSys d (by omega) d (fun k : Fin (m + 1) => (k : ℕ)) (fun _ => Polynomial.X)
      (fun k : Fin (m + 1) => eulerGap d k) := by
  intro k
  ext n
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_expand, Polynomial.coeff_coe,
    Polynomial.coeff_X]
  rcases n with _ | _ | n'
  · have hno : ¬ ∃ j : ℕ, d ^ j = 0 := fun ⟨j, hj⟩ => pow_ne_zero j (by omega) hj
    rw [coeff_eulerGap_of_not_exists hno, Nat.zero_div, coeff_eulerGap_of_not_exists hno]
    simp
  · have h1 : ∃ j : ℕ, d ^ j = 1 := ⟨0, pow_zero d⟩
    have hndvd : ¬ d ∣ 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [coeff_eulerGap_of_exists h1, ite_eq_right hndvd, ite_eq_left rfl]
    simp
  · set N := n' + 2
    have hX0 : (if 1 = N then (1 : ℚ) else 0) = 0 := ite_eq_right (by omega)
    rw [hX0, add_zero]
    by_cases hdvd : d ∣ N
    · rw [ite_eq_left hdvd]
      have hiff : (∃ j : ℕ, d ^ j = N / d) ↔ (∃ j : ℕ, d ^ j = N) :=
        ⟨fun ⟨j, hj⟩ => ⟨j + 1, by rw [pow_succ', hj, Nat.mul_div_cancel' hdvd]⟩,
         fun ⟨j, hj⟩ => by
           rcases j with _ | j
           · simp at hj; omega
           · have hmul : N = d * d ^ j := by rw [← hj, pow_succ']
             exact ⟨j, by rw [hmul, Nat.mul_div_cancel_left _ (by omega)]⟩⟩
      by_cases hex : ∃ j : ℕ, d ^ j = N / d
      · rw [coeff_eulerGap_of_exists (hiff.mp hex), coeff_eulerGap_of_exists hex]
        have hN : (N : ℚ) = (d : ℚ) * ((N / d : ℕ) : ℚ) := by
          have hNat : N = d * (N / d) := (Nat.mul_div_cancel' hdvd).symm
          exact_mod_cast hNat
        rw [hN, mul_pow]
      · have hnot : ¬ ∃ j : ℕ, d ^ j = N := fun h => hex (hiff.mpr h)
        rw [coeff_eulerGap_of_not_exists hnot, coeff_eulerGap_of_not_exists hex, mul_zero]
    · have hnot : ¬ ∃ j : ℕ, d ^ j = N := by
        rintro ⟨j, hj⟩
        rcases j with _ | j
        · simp at hj; omega
        · exact hdvd ⟨d ^ j, by rw [← hj, pow_succ']⟩
      rw [ite_eq_right hdvd, coeff_eulerGap_of_not_exists hnot, mul_zero]

/-- N5b.  The gap family solves the system with `e = 0`, `b_i = z^{m_i}`. -/
theorem gapSeries_mahlerSys (d : ℕ) (hd : 2 ≤ d) {r : ℕ} (m : Fin r → ℕ) (hm : ∀ i, ¬ d ∣ m i) :
    MahlerSys d (by omega) d (fun _ : Fin r => 0) (fun i => Polynomial.X ^ m i)
      (fun i => gapSeries d (m i)) := by
  intro i
  ext n
  rw [map_add, PowerSeries.coeff_C_mul, pow_zero, one_mul,
    PowerSeries.coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_X_pow]
  by_cases hnm : n = m i
  · subst hnm
    rw [coeff_gapSeries_of_exists ⟨0, by simp⟩, ite_eq_right (hm i), ite_eq_left rfl, zero_add]
  · rw [ite_eq_right hnm, add_zero]
    by_cases hdvd : d ∣ n
    · rw [ite_eq_left hdvd]
      have hiff : (∃ j : ℕ, m i * d ^ j = n / d) ↔ (∃ j : ℕ, m i * d ^ j = n) :=
        ⟨fun ⟨j, hj⟩ => ⟨j + 1, by
           rw [pow_succ, ← mul_assoc, hj, Nat.div_mul_cancel hdvd]⟩,
         fun ⟨j, hj⟩ => by
           rcases j with _ | j
           · simp at hj; exact absurd hj.symm hnm
           · have hmul : n = (m i * d ^ j) * d := by rw [← hj, pow_succ, mul_assoc]
             exact ⟨j, by rw [hmul, Nat.mul_div_cancel _ (by omega)]⟩⟩
      by_cases hex : ∃ j : ℕ, m i * d ^ j = n / d
      · rw [coeff_gapSeries_of_exists (hiff.mp hex), coeff_gapSeries_of_exists hex]
      · have hnot : ¬ ∃ j : ℕ, m i * d ^ j = n := fun h => hex (hiff.mpr h)
        rw [coeff_gapSeries_of_not_exists hnot, coeff_gapSeries_of_not_exists hex]
    · have hnot : ¬ ∃ j : ℕ, m i * d ^ j = n := by
        rintro ⟨j, hj⟩
        rcases j with _ | j
        · simp at hj; exact hnm hj.symm
        · exact hdvd ⟨m i * d ^ j, by rw [← hj, pow_succ]; ring⟩
      rw [ite_eq_right hdvd, coeff_gapSeries_of_not_exists hnot]

/-- N5b.  No non-trivial rational multiple of one `g_k` is rational (gaps `d^n`). -/
theorem eulerGap_not_rational (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (a p : Polynomial ℚ) (ha : a ≠ 0) :
    ((a : Polynomial ℚ) : PowerSeries ℚ) * eulerGap d k ≠ ((p : Polynomial ℚ) : PowerSeries ℚ) := by
  intro hEq
  set J : ℕ := a.natDegree + p.natDegree + 2
  set M : ℕ := d ^ J
  have hJ_lt : J < M := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hd J)
  have hdeg_a : a.natDegree < M := by omega
  have hdeg_p : p.natDegree < M + a.natDegree := by omega
  have hgap : ∀ t < a.natDegree, PowerSeries.coeff (M + a.natDegree - t) (eulerGap d k) = 0 := by
    intro t ht
    set N : ℕ := M + a.natDegree - t
    have hlow : d ^ J < N := by change M < M + a.natDegree - t; omega
    have hhigh : N < d ^ (J + 1) := by
      have hle_2M : 2 * M ≤ d * M := Nat.mul_le_mul_right M hd
      have hpow_succ : d ^ (J + 1) = d * M := by rw [pow_succ']
      omega
    have hnot : ¬ ∃ j : ℕ, d ^ j = N := by
      rintro ⟨j, hj⟩
      by_cases hjJ : j ≤ J
      · have hle : d ^ j ≤ d ^ J := Nat.pow_le_pow_right (by omega) hjJ
        omega
      · have hge : d ^ (J + 1) ≤ d ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    exact coeff_eulerGap_of_not_exists hnot
  have hcoeff := congrArg (PowerSeries.coeff (M + a.natDegree)) hEq
  rw [coeff_poly_mul_eq_leadingCoeff_mul a (eulerGap d k) M hgap,
    coeff_eulerGap_of_exists ⟨J, rfl⟩, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_p] at hcoeff
  have hM_ne : ((M : ℕ) : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (pow_ne_zero J (by omega)))
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha) hM_ne hcoeff

/-- N5b.  No non-trivial rational combination of the gap family is rational: the exponents
`m_i d^n` are pairwise distinct and their gaps tend to infinity. -/
theorem gapSeries_combination_not_rational (d : ℕ) (hd : 2 ≤ d) {r : ℕ} (m : Fin r → ℕ)
    (hm : ∀ i, ¬ d ∣ m i) (hinj : Function.Injective m) (lam : Fin r → ℚ) (hlam : ∃ i, lam i ≠ 0)
    (a p : Polynomial ℚ) (ha : a ≠ 0) :
    ((a : Polynomial ℚ) : PowerSeries ℚ) * ∑ i, PowerSeries.C (lam i) * gapSeries d (m i) ≠
      ((p : Polynomial ℚ) : PowerSeries ℚ) := by
  intro hEq
  obtain ⟨i₀, hi₀⟩ := hlam
  set S : PowerSeries ℚ := ∑ i, PowerSeries.C (lam i) * gapSeries d (m i)
  set M0 : ℕ := ∑ t : Fin r, m t
  set K : ℕ := a.natDegree + p.natDegree + 2
  set M : ℕ := m i₀ * d ^ (M0 + K)
  have hm0_pos : 1 ≤ m i₀ := by
    by_contra hlt
    have hz : m i₀ = 0 := by omega
    exact hm i₀ (hz ▸ dvd_zero d)
  have hK_lt : K < d ^ K := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hd K)
  have hK_le_M : d ^ K ≤ M := by
    calc
      d ^ K ≤ d ^ (M0 + K) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 1 * d ^ (M0 + K) := (one_mul _).symm
      _ ≤ m i₀ * d ^ (M0 + K) := Nat.mul_le_mul_right _ hm0_pos
  have hdeg_p : p.natDegree < M + a.natDegree := by omega
  have hgap : ∀ t < a.natDegree, PowerSeries.coeff (M + a.natDegree - t) S = 0 := by
    intro t ht
    refine coeff_gap_sum_eq_zero lam ?_
    intro i j hij
    have hgt : M < m i * d ^ j := by omega
    have hbd : M + d ^ K ≤ m i * d ^ j := gap_exp_lower_bound hd hm i₀ i K j hgt
    omega
  have hcoeff := congrArg (PowerSeries.coeff (M + a.natDegree)) hEq
  rw [coeff_poly_mul_eq_leadingCoeff_mul a S M hgap, coeff_gap_sum_eq hd hm hinj lam i₀ (M0 + K),
    Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_p] at hcoeff
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha) hi₀ hcoeff

end PiTower.Staging.W33N5bGapSeriesNotRational
