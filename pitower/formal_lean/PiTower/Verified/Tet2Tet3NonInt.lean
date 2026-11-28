import PiTower.Verified.Defs
import PiTower.Verified.IntervalBounds

/-!
# Unconditional Non-Integrality of `tetration Real.pi 2` and `tetration Real.pi 3`,
and Exact Digit Bounds for `tetration Real.pi 4` (`PiTower.Verified.Tet2Tet3NonInt`)

Machine-checked Rung 5 numerical closure theorems (pure Lean 4 kernel proofs):
- **Milestone I.1**:
  * `tet2_pi_bounds`: `36 < tetration Real.pi 2 ∧ tetration Real.pi 2 < 37`
  * `tet2_pi_not_int`: `¬ ∃ N : ℤ, tetration Real.pi 2 = (N : ℝ)`
- **Silver Stretch Milestone I.2**:
  * `tet3_pi_bounds`: `1340164183006357435 < tetration Real.pi 3 ∧ tetration Real.pi 3 < 1340164183006357436`
  * `tet3_pi_not_int`: `¬ ∃ N : ℤ, tetration Real.pi 3 = (N : ℝ)`
  * `tet4_pi_exact_digit_bounds`: exact `log N` bracket in multiples of `Real.log Real.pi`
  * `tet4_pi_log10_bounds` and `tet4_pi_decimal_digit_bounds`: any hypothetical integer
    `N = tetration Real.pi 4` satisfies `10 ^ 666262452970848503 < N < 10 ^ 666262452970848504`,
    i.e. `N` has exactly `666,262,452,970,848,504` decimal digits.
-/

namespace PiTower

open Finset

/-- Any real strictly between two consecutive integers `k` and `k + 1` is not an integer. -/
theorem not_exists_int_of_strict_bracket {x : ℝ} {k : ℤ}
    (hlo : (k : ℝ) < x) (hhi : x < ((k + 1 : ℤ) : ℝ)) :
    ¬ ∃ N : ℤ, x = (N : ℝ) := by
  rintro ⟨N, rfl⟩
  have h1 : k < N := by exact_mod_cast hlo
  have h2 : N < k + 1 := by exact_mod_cast hhi
  omega

/-! ## Section 1: 25-Digit Enclosure and Non-Integrality of `tetration Real.pi 2` -/

/-- Enclosure of `Real.exp (143851 / 40000)` via `14`-term Taylor series at `/128` + 7 squarings. -/
private theorem exp_a2_bounds :
    (364621596170833887820201652023 / 10 ^ 28 : ℝ) ≤ Real.exp (143851 / 40000 : ℝ) ∧
      Real.exp (143851 / 40000 : ℝ) ≤ (364621596170833887820201656021 / 10 ^ 28 : ℝ) := by
  have ht := exp_taylor_bounds (x := (143851 / 5120000 : ℝ)) (by norm_num) (n := 14) (by decide)
  have h0 :
      (1028494310689669728846020750984 / 10 ^ 30 : ℝ) ≤ Real.exp (143851 / 5120000 : ℝ) ∧
        Real.exp (143851 / 5120000 : ℝ) ≤ (1028494310689669728846020750985 / 10 ^ 30 : ℝ) :=
    ⟨le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) ht.1,
     le_trans ht.2 (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])⟩
  have h1 := exp_sq_step (by norm_num) h0
    (lo' := (10578005471210188842703947519 / 10 ^ 28 : ℝ)) (by norm_num)
    (hi' := (10578005471210188842703947520 / 10 ^ 28 : ℝ)) (by norm_num)
  have h2 := exp_sq_step (by norm_num) h1
    (lo' := (11189419974895268929717520992 / 10 ^ 28 : ℝ)) (by norm_num)
    (hi' := (11189419974895268929717520995 / 10 ^ 28 : ℝ)) (by norm_num)
  have h3 := exp_sq_step (by norm_num) h2
    (lo' := (12520311937458524076536716958 / 10 ^ 28 : ℝ)) (by norm_num)
    (hi' := (12520311937458524076536716966 / 10 ^ 28 : ℝ)) (by norm_num)
  have h4 := exp_sq_step (by norm_num) h3
    (lo' := (15675821101126642090693936222 / 10 ^ 28 : ℝ)) (by norm_num)
    (hi' := (15675821101126642090693936243 / 10 ^ 28 : ℝ)) (by norm_num)
  have h5 := exp_sq_step (by norm_num) h4
    (lo' := (24573136719452728971616556054 / 10 ^ 28 : ℝ)) (by norm_num)
    (hi' := (24573136719452728971616556121 / 10 ^ 28 : ℝ)) (by norm_num)
  have h6 := exp_sq_step (by norm_num) h5
    (lo' := (60383904823291602679357676823 / 10 ^ 28 : ℝ)) (by norm_num)
    (hi' := (60383904823291602679357677154 / 10 ^ 28 : ℝ)) (by norm_num)
  have h7 := exp_sq_step (by norm_num) h6
    (lo' := (364621596170833887820201652023 / 10 ^ 28 : ℝ)) (by norm_num)
    (hi' := (364621596170833887820201656021 / 10 ^ 28 : ℝ)) (by norm_num)
  convert h7 using 2 <;> norm_num

/-- 25-decimal-digit enclosure of `tetration Real.pi 2 = Real.pi ^ Real.pi`. -/
theorem tet2_pi_bounds_d25 :
    (364621596072079117709908257 / 10 ^ 25 : ℝ) < tetration Real.pi 2 ∧
      tetration Real.pi 2 < (364621596072079117709908265 / 10 ^ 25 : ℝ) := by
  have hpi := pi_bounds_d28
  have hlp := log_pi_bounds_d27
  set x2_lo : ℝ := 359627499972915819808600175 / 10 ^ 26
  set x2_hi : ℝ := 359627499972915819808600176 / 10 ^ 26
  have hx2_lo : x2_lo < Real.pi * Real.log Real.pi := by
    have hmul : (31415926535897932384626433832 / 10 ^ 28 : ℝ) *
        (1144729885849400174143427351 / 10 ^ 27 : ℝ) < Real.pi * Real.log Real.pi :=
      mul_lt_mul hpi.1 hlp.1.le (by norm_num) Real.pi_pos.le
    have hnum : x2_lo ≤ (31415926535897932384626433832 / 10 ^ 28 : ℝ) *
        (1144729885849400174143427351 / 10 ^ 27 : ℝ) := by norm_num [x2_lo]
    exact lt_of_le_of_lt hnum hmul
  have hx2_hi : Real.pi * Real.log Real.pi < x2_hi := by
    have hmul : Real.pi * Real.log Real.pi <
        (31415926535897932384626433833 / 10 ^ 28 : ℝ) *
          (1144729885849400174143427352 / 10 ^ 27 : ℝ) :=
      mul_lt_mul hpi.2 hlp.2.le (by linarith) (by norm_num)
    have hnum : (31415926535897932384626433833 / 10 ^ 28 : ℝ) *
        (1144729885849400174143427352 / 10 ^ 27 : ℝ) ≤ x2_hi := by norm_num [x2_hi]
    exact lt_of_lt_of_le hmul hnum
  have ha2 := exp_a2_bounds
  have hd_lo_t := exp_taylor_bounds (x := x2_lo - 143851 / 40000) (by norm_num [x2_lo])
    (n := 4) (by decide)
  have hd_hi_t := exp_taylor_bounds (x := x2_hi - 143851 / 40000) (by norm_num [x2_hi])
    (n := 4) (by decide)
  have hed_lo : (9999999997291581981226793908 / 10 ^ 28 : ℝ) ≤
      Real.exp (x2_lo - 143851 / 40000) :=
    le_trans (by norm_num [x2_lo, Finset.sum_range_succ, Nat.factorial_succ]) hd_lo_t.1
  have hed_hi : Real.exp (x2_hi - 143851 / 40000) ≤
      (9999999997291581981226794009 / 10 ^ 28 : ℝ) :=
    le_trans hd_hi_t.2 (by norm_num [x2_hi, Finset.sum_range_succ, Nat.factorial_succ])
  have htet2_eq : tetration Real.pi 2 = Real.exp (Real.pi * Real.log Real.pi) := by
    rw [tetration_two, Real.rpow_def_of_pos Real.pi_pos, mul_comm]
  rw [htet2_eq]
  constructor
  · have h1 : (364621596072079117709908257 / 10 ^ 25 : ℝ) ≤ Real.exp x2_lo := by
      have hsum : x2_lo = 143851 / 40000 + (x2_lo - 143851 / 40000) := by ring
      rw [hsum, Real.exp_add]
      have hmul := mul_le_mul ha2.1 hed_lo (by norm_num) (Real.exp_pos _).le
      exact le_trans (by norm_num) hmul
    exact lt_of_le_of_lt h1 (Real.exp_lt_exp.mpr hx2_lo)
  · have h2 : Real.exp x2_hi ≤ (364621596072079117709908265 / 10 ^ 25 : ℝ) := by
      have hsum : x2_hi = 143851 / 40000 + (x2_hi - 143851 / 40000) := by ring
      rw [hsum, Real.exp_add]
      have hmul := mul_le_mul ha2.2 hed_hi (Real.exp_pos _).le (by norm_num)
      exact le_trans hmul (by norm_num)
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hx2_hi) h2

/-- **Milestone I.1 (bounds)**: `36 < π ^ π < 37`. -/
theorem tet2_pi_bounds :
    (36 : ℝ) < tetration Real.pi 2 ∧ tetration Real.pi 2 < 37 := by
  have h := tet2_pi_bounds_d25
  constructor <;> linarith

/-- **Milestone I.1 (non-integrality)**: `π ^ π` is not an integer. -/
theorem tet2_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 2 = (N : ℝ) := by
  have h := tet2_pi_bounds
  refine not_exists_int_of_strict_bracket (k := 36) ?_ ?_
  · push_cast; exact h.1
  · have hcast : (((36 : ℤ) + 1 : ℤ) : ℝ) = (37 : ℝ) := by norm_num
    rw [hcast]; exact h.2

/-! ## Section 2: Exact Integer Bracket and Non-Integrality of `tetration Real.pi 3` -/

/-- Enclosure of `Real.exp (208696619 / 5000000)` via `14`-term Taylor series at `/2048` + 11 squarings. -/
private theorem exp_a3_bounds :
    (134016417633003107588837250243 / 10 ^ 11 : ℝ) ≤ Real.exp (208696619 / 5000000 : ℝ) ∧
      Real.exp (208696619 / 5000000 : ℝ) ≤ (134016417633003107588837253409 / 10 ^ 11 : ℝ) := by
  have ht := exp_taylor_bounds (x := (208696619 / 10240000000 : ℝ)) (by norm_num)
    (n := 14) (by decide)
  have h0 :
      (1020589630298925804626387976298 / 10 ^ 30 : ℝ) ≤ Real.exp (208696619 / 10240000000 : ℝ) ∧
        Real.exp (208696619 / 10240000000 : ℝ) ≤ (1020589630298925804626387976299 / 10 ^ 30 : ℝ) :=
    ⟨le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) ht.1,
     le_trans ht.2 (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])⟩
  have h1 := exp_sq_step (by norm_num) h0
    (lo' := (104160319347369805277155182260 / 10 ^ 29 : ℝ)) (by norm_num)
    (hi' := (104160319347369805277155182261 / 10 ^ 29 : ℝ)) (by norm_num)
  have h2 := exp_sq_step (by norm_num) h1
    (lo' := (108493721265460605779385160116 / 10 ^ 29 : ℝ)) (by norm_num)
    (hi' := (108493721265460605779385160120 / 10 ^ 29 : ℝ)) (by norm_num)
  have h3 := exp_sq_step (by norm_num) h2
    (lo' := (117708875540274588703085354470 / 10 ^ 29 : ℝ)) (by norm_num)
    (hi' := (117708875540274588703085354480 / 10 ^ 29 : ℝ)) (by norm_num)
  have h4 := exp_sq_step (by norm_num) h3
    (lo' := (138553793809558533465524034055 / 10 ^ 29 : ℝ)) (by norm_num)
    (hi' := (138553793809558533465524034080 / 10 ^ 29 : ℝ)) (by norm_num)
  have h5 := exp_sq_step (by norm_num) h4
    (lo' := (191971537790216605897165984088 / 10 ^ 29 : ℝ)) (by norm_num)
    (hi' := (191971537790216605897165984158 / 10 ^ 29 : ℝ)) (by norm_num)
  have h6 := exp_sq_step (by norm_num) h5
    (lo' := (368530713215405624184467200546 / 10 ^ 29 : ℝ)) (by norm_num)
    (hi' := (368530713215405624184467200815 / 10 ^ 29 : ℝ)) (by norm_num)
  have h7 := exp_sq_step (by norm_num) h6
    (lo' := (135814886583055545576223064814 / 10 ^ 28 : ℝ)) (by norm_num)
    (hi' := (135814886583055545576223065014 / 10 ^ 28 : ℝ)) (by norm_num)
  have h8 := exp_sq_step (by norm_num) h7
    (lo' := (184456834175682412481588489437 / 10 ^ 27 : ℝ)) (by norm_num)
    (hi' := (184456834175682412481588489981 / 10 ^ 27 : ℝ)) (by norm_num)
  have h9 := exp_sq_step (by norm_num) h8
    (lo' := (340243236741151992225361021601 / 10 ^ 25 : ℝ)) (by norm_num)
    (hi' := (340243236741151992225361023609 / 10 ^ 25 : ℝ)) (by norm_num)
  have h10 := exp_sq_step (by norm_num) h9
    (lo' := (115765460148095600954513626095 / 10 ^ 20 : ℝ)) (by norm_num)
    (hi' := (115765460148095600954513627462 / 10 ^ 20 : ℝ)) (by norm_num)
  have h11 := exp_sq_step (by norm_num) h10
    (lo' := (134016417633003107588837250243 / 10 ^ 11 : ℝ)) (by norm_num)
    (hi' := (134016417633003107588837253409 / 10 ^ 11 : ℝ)) (by norm_num)
  convert h11 using 2 <;> norm_num

/-- Fractional enclosure of `tetration Real.pi 3` to 6 decimal places. -/
theorem tet3_pi_bounds_d6 :
    (1340164183006357435297439 / 10 ^ 6 : ℝ) < tetration Real.pi 3 ∧
      tetration Real.pi 3 < (1340164183006357435297453 / 10 ^ 6 : ℝ) := by
  have ht2 := tet2_pi_bounds_d25
  have hlp := log_pi_bounds_d27
  set x3_lo : ℝ := 4173932380498172273270431 / 10 ^ 23
  set x3_hi : ℝ := 4173932380498172273270432 / 10 ^ 23
  have ht2_pos : 0 < tetration Real.pi 2 := tetration_pos Real.pi_pos 2
  have hx3_lo : x3_lo < tetration Real.pi 2 * Real.log Real.pi := by
    have hmul : (364621596072079117709908257 / 10 ^ 25 : ℝ) *
        (1144729885849400174143427351 / 10 ^ 27 : ℝ) <
          tetration Real.pi 2 * Real.log Real.pi :=
      mul_lt_mul ht2.1 hlp.1.le (by norm_num) ht2_pos.le
    have hnum : x3_lo ≤ (364621596072079117709908257 / 10 ^ 25 : ℝ) *
        (1144729885849400174143427351 / 10 ^ 27 : ℝ) := by norm_num [x3_lo]
    exact lt_of_le_of_lt hnum hmul
  have hx3_hi : tetration Real.pi 2 * Real.log Real.pi < x3_hi := by
    have hmul : tetration Real.pi 2 * Real.log Real.pi <
        (364621596072079117709908265 / 10 ^ 25 : ℝ) *
          (1144729885849400174143427352 / 10 ^ 27 : ℝ) :=
      mul_lt_mul ht2.2 hlp.2.le (by linarith) (by norm_num)
    have hnum : (364621596072079117709908265 / 10 ^ 25 : ℝ) *
        (1144729885849400174143427352 / 10 ^ 27 : ℝ) ≤ x3_hi := by norm_num [x3_hi]
    exact lt_of_lt_of_le hmul hnum
  have ha3 := exp_a3_bounds
  have hd_lo_t := exp_taylor_bounds (x := x3_lo - 208696619 / 5000000) (by norm_num [x3_lo])
    (n := 4) (by decide)
  have hd_hi_t := exp_taylor_bounds (x := x3_hi - 208696619 / 5000000) (by norm_num [x3_hi])
    (n := 4) (by decide)
  have hed_lo : (10000000049817227451130907133 / 10 ^ 28 : ℝ) ≤
      Real.exp (x3_lo - 208696619 / 5000000) :=
    le_trans (by norm_num [x3_lo, Finset.sum_range_succ, Nat.factorial_succ]) hd_lo_t.1
  have hed_hi : Real.exp (x3_hi - 208696619 / 5000000) ≤
      (10000000049817227451131007134 / 10 ^ 28 : ℝ) :=
    le_trans hd_hi_t.2 (by norm_num [x3_hi, Finset.sum_range_succ, Nat.factorial_succ])
  have htet3_eq : tetration Real.pi 3 = Real.exp (tetration Real.pi 2 * Real.log Real.pi) := by
    rw [tetration_succ, Real.rpow_def_of_pos Real.pi_pos, mul_comm]
  rw [htet3_eq]
  constructor
  · have h1 : (1340164183006357435297439 / 10 ^ 6 : ℝ) ≤ Real.exp x3_lo := by
      have hsum : x3_lo = 208696619 / 5000000 + (x3_lo - 208696619 / 5000000) := by ring
      rw [hsum, Real.exp_add]
      have hmul := mul_le_mul ha3.1 hed_lo (by norm_num) (Real.exp_pos _).le
      exact le_trans (by norm_num) hmul
    exact lt_of_le_of_lt h1 (Real.exp_lt_exp.mpr hx3_lo)
  · have h2 : Real.exp x3_hi ≤ (1340164183006357435297453 / 10 ^ 6 : ℝ) := by
      have hsum : x3_hi = 208696619 / 5000000 + (x3_hi - 208696619 / 5000000) := by ring
      rw [hsum, Real.exp_add]
      have hmul := mul_le_mul ha3.2 hed_hi (Real.exp_pos _).le (by norm_num)
      exact le_trans hmul (by norm_num)
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hx3_hi) h2

/-- **Silver Stretch Milestone I.2 (bounds)**:
`1340164183006357435 < tetration Real.pi 3 < 1340164183006357436`. -/
theorem tet3_pi_bounds :
    (1340164183006357435 : ℝ) < tetration Real.pi 3 ∧
      tetration Real.pi 3 < (1340164183006357436 : ℝ) := by
  have h := tet3_pi_bounds_d6
  constructor <;> linarith

/-- **Silver Stretch Milestone I.2 (non-integrality)**: `π ^ (π ^ π)` is not an integer. -/
theorem tet3_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 3 = (N : ℝ) := by
  have h := tet3_pi_bounds
  refine not_exists_int_of_strict_bracket (k := 1340164183006357435) ?_ ?_
  · push_cast; exact h.1
  · have hcast : (((1340164183006357435 : ℤ) + 1 : ℤ) : ℝ) = (1340164183006357436 : ℝ) := by
      norm_num
    rw [hcast]; exact h.2

/-! ## Section 3: Exact Logarithmic and Decimal-Digit Bounds for `tetration Real.pi 4` -/

/-- **Silver Stretch Milestone I.2 (logarithmic height enclosure)**:
Any hypothetical integer `N = tetration Real.pi 4` satisfies
`1340164183006357435 * log π < log N < 1340164183006357436 * log π`. -/
theorem tet4_pi_exact_digit_bounds (N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) :
    (1340164183006357435 : ℝ) * Real.log Real.pi < Real.log (N : ℝ) ∧
      Real.log (N : ℝ) < (1340164183006357436 : ℝ) * Real.log Real.pi := by
  have hlogN : Real.log (N : ℝ) = tetration Real.pi 3 * Real.log Real.pi := by
    rw [← hN, tetration_succ, Real.rpow_def_of_pos Real.pi_pos, Real.log_exp, mul_comm]
  have hlogpi_pos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have ht3 := tet3_pi_bounds
  rw [hlogN]
  exact ⟨mul_lt_mul_of_pos_right ht3.1 hlogpi_pos,
    mul_lt_mul_of_pos_right ht3.2 hlogpi_pos⟩

/-- Base-10 logarithmic enclosure for any hypothetical integer `N = tetration Real.pi 4`. -/
theorem tet4_pi_log10_bounds (N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) :
    (666262452970848503 : ℝ) * Real.log 10 < Real.log (N : ℝ) ∧
      Real.log (N : ℝ) < (666262452970848504 : ℝ) * Real.log 10 := by
  have hlogN : Real.log (N : ℝ) = tetration Real.pi 3 * Real.log Real.pi := by
    rw [← hN, tetration_succ, Real.rpow_def_of_pos Real.pi_pos, Real.log_exp, mul_comm]
  have ht3 := tet3_pi_bounds_d6
  have hlp := log_pi_bounds_d27
  have hl10 := log_ten_bounds_d27
  have ht3_pos : 0 < tetration Real.pi 3 := tetration_pos Real.pi_pos 3
  rw [hlogN]
  constructor
  · have h1 : (666262452970848503 : ℝ) * Real.log 10 <
        (666262452970848503 : ℝ) * (2302585092994045684017991455 / 10 ^ 27 : ℝ) :=
      mul_lt_mul_of_pos_left hl10.2 (by norm_num)
    have h2 : (666262452970848503 : ℝ) * (2302585092994045684017991455 / 10 ^ 27 : ℝ) <
        (1340164183006357435297439 / 10 ^ 6 : ℝ) * (1144729885849400174143427351 / 10 ^ 27 : ℝ) := by
      norm_num
    have h3 : (1340164183006357435297439 / 10 ^ 6 : ℝ) *
        (1144729885849400174143427351 / 10 ^ 27 : ℝ) <
          tetration Real.pi 3 * Real.log Real.pi :=
      mul_lt_mul ht3.1 hlp.1.le (by norm_num) ht3_pos.le
    linarith
  · have h1 : tetration Real.pi 3 * Real.log Real.pi <
        (1340164183006357435297453 / 10 ^ 6 : ℝ) * (1144729885849400174143427352 / 10 ^ 27 : ℝ) :=
      mul_lt_mul ht3.2 hlp.2.le (by linarith) (by norm_num)
    have h2 : (1340164183006357435297453 / 10 ^ 6 : ℝ) *
        (1144729885849400174143427352 / 10 ^ 27 : ℝ) <
          (666262452970848504 : ℝ) * (2302585092994045684017991454 / 10 ^ 27 : ℝ) := by
      norm_num
    have h3 : (666262452970848504 : ℝ) * (2302585092994045684017991454 / 10 ^ 27 : ℝ) <
        (666262452970848504 : ℝ) * Real.log 10 :=
      mul_lt_mul_of_pos_left hl10.1 (by norm_num)
    linarith

private theorem int_pow_lt_of_mul_log_lt {b e : ℕ} {N : ℤ}
    (hb : (0 : ℝ) < (b : ℝ)) (hN : (0 : ℝ) < (N : ℝ))
    (h : (e : ℝ) * Real.log (b : ℝ) < Real.log (N : ℝ)) :
    (b : ℤ) ^ e < N := by
  have h1 : Real.log ((b : ℝ) ^ e) < Real.log (N : ℝ) := by
    rw [Real.log_pow]
    exact h
  have h2 : (b : ℝ) ^ e < (N : ℝ) := by
    have := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log (pow_pos hb e), Real.exp_log hN] at this
  have hcast : (((b : ℤ) ^ e : ℤ) : ℝ) = (b : ℝ) ^ e := by
    rw [Int.cast_pow, Int.cast_natCast]
  rw [← hcast] at h2
  exact Int.cast_lt.mp h2

private theorem lt_int_pow_of_log_lt_mul {b e : ℕ} {N : ℤ}
    (hb : (0 : ℝ) < (b : ℝ)) (hN : (0 : ℝ) < (N : ℝ))
    (h : Real.log (N : ℝ) < (e : ℝ) * Real.log (b : ℝ)) :
    N < (b : ℤ) ^ e := by
  have h1 : Real.log (N : ℝ) < Real.log ((b : ℝ) ^ e) := by
    rw [Real.log_pow]
    exact h
  have h2 : (N : ℝ) < (b : ℝ) ^ e := by
    have := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log hN, Real.exp_log (pow_pos hb e)] at this
  have hcast : (((b : ℤ) ^ e : ℤ) : ℝ) = (b : ℝ) ^ e := by
    rw [Int.cast_pow, Int.cast_natCast]
  rw [← hcast] at h2
  exact Int.cast_lt.mp h2

/-- **Decimal-digit corollary**: Any hypothetical integer `N = tetration Real.pi 4` satisfies
`10 ^ 666262452970848503 < N < 10 ^ 666262452970848504` (exact `666,262,452,970,848,504` digits). -/
theorem tet4_pi_decimal_digit_bounds (N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) :
    (10 : ℤ) ^ 666262452970848503 < N ∧ N < (10 : ℤ) ^ 666262452970848504 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    rw [← hN]
    exact tetration_pos Real.pi_pos 4
  have hlog := tet4_pi_log10_bounds N hN
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using
      int_pow_lt_of_mul_log_lt (b := 10) (e := 666262452970848503) (by norm_num) hN_pos
        (by simpa only [Nat.cast_ofNat] using hlog.1)
  · simpa only [Nat.cast_ofNat] using
      lt_int_pow_of_log_lt_mul (b := 10) (e := 666262452970848504) (by norm_num) hN_pos
        (by simpa only [Nat.cast_ofNat] using hlog.2)

end PiTower
