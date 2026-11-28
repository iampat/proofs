/-!
# Irrationality of √2 (Pure Lean 4, Zero Mathlib)

We prove that there are no natural numbers `a` and `b` with `b ≠ 0` and
`a * a = 2 * (b * b)`. No imports at all — only Lean 4's built-in core!
-/

/-- If `n * n` is even, then `n` is even. -/
theorem even_of_sq_even (n : Nat) (h : n * n % 2 = 0) : n % 2 = 0 := by
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · exact h0
  · -- If `n % 2 = 1`, write `n = 2 * k + 1` where `k = n / 2`.
    let k := n / 2
    have hn : n = 2 * k + 1 := by omega
    have hsq : n * n = 2 * (2 * (k * k) + 2 * k) + 1 := by
      rw [hn]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc,
        Nat.mul_left_comm]
      omega
    omega

/-- There are no natural numbers `a, b` with `b ≠ 0` such that `a² = 2 * b²`. -/
theorem sqrt2_irrational (a b : Nat) (hb : b ≠ 0) : a * a ≠ 2 * (b * b) := by
  intro h
  -- 1. Since `a * a = 2 * (b * b)`, `a * a` is even, so `a` is even.
  have ha_sq_even : a * a % 2 = 0 := by omega
  have ha_even : a % 2 = 0 := even_of_sq_even a ha_sq_even

  -- 2. Write `a = 2 * a'` where `a' = a / 2`.
  let a' := a / 2
  have ha_eq : a = 2 * a' := by omega

  -- 3. Substitute `a = 2 * a'` into `a * a = 2 * (b * b)` to get `b * b = 2 * (a' * a')`.
  have hb_eq : b * b = 2 * (a' * a') := by
    have h1 : (2 * a') * (2 * a') = 2 * (b * b) := by rw [← ha_eq]; exact h
    have h2 : 2 * (2 * (a' * a')) = 2 * (b * b) := by
      calc
        2 * (2 * (a' * a')) = (2 * a') * (2 * a') := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ = 2 * (b * b) := h1
    omega

  -- 4. Show `a' ≠ 0` (otherwise `b * b = 0`, contradicting `b ≠ 0`).
  have ha'_ne : a' ≠ 0 := by
    intro h0
    rw [h0] at hb_eq
    have hbb0 : b * b = 0 := by omega
    rcases Nat.mul_eq_zero.mp hbb0 with hzero | hzero <;> exact hb hzero

  -- 5. Show `b < a` so the recursive descent terminates.
  have hb_lt_a : b < a := by
    rcases Nat.lt_or_ge b a with hlt | hle
    · exact hlt
    · have hsq_le : a * a ≤ b * b := Nat.mul_le_mul hle hle
      have hb_sq_pos : 0 < b * b :=
        Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hb)
      omega

  -- 6. Apply the theorem recursively to `(b, a')` — infinite descent!
  exact sqrt2_irrational b a' ha'_ne hb_eq
termination_by a

#print axioms sqrt2_irrational
