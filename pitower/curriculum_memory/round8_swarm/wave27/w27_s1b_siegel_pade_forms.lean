import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.SiegelAndSubharmonicBounds

/-
# Siegel's auxiliary forms for strict `E`-functions with rational coefficients

Staging module of Strike 3 (Wave 27, node S1b). Standalone: `Rform` and `IsEFunQ` are replicas of
the definitions owned by the S2 and S1a modules of the same wave, to be identified at promotion.

Main result, `siegel_pade_forms`. Let `f_1, ..., f_m` be strict `E`-functions with rational
coefficients and let `s ≥ 1`. There is a constant `C` such that for every `u ≥ 1`, with
`n = s u`, there are integer polynomials `P_1, ..., P_m`, not all zero, of degree at most `n` and
height at most `fact(n) C^n`, whose form `R = sum_j P_j f_j` vanishes at `0` to order `m n - u` and
has Taylor coefficients bounded by `fact(n) C^(n + ν) / fact(ν)`.

Construction. Write `f_j = sum_k a_{j,k} X^k / fact(k)` and look for
`P_j = sum_{l ≤ n} (fact(n)/fact(l)) d_j x_{j,l} X^l`, where `d_j` is a common denominator of
`a_{j,0}, ..., a_{j,mn}`. The coefficient of `X^ν` in `R` is
`(fact(n)/fact(ν)) sum_{j,l} C(ν,l) (d_j a_{j,ν-l}) x_{j,l}`, so the vanishing conditions are
`m n - u` linear equations with integer coefficients of size at most `2^(mn) C₀^(mn+1)` in `m (n + 1)`
unknowns. The box principle (`siegel_pigeonhole_int` with `siegel_height_criterion`) gives a
nonzero solution of size at most `K^(m s)`, `K = m (n + 1) 2^(mn) C₀^(mn+1)`, which is
geometric in `n` because the exponent `m s` does not depend on `u`.

O3, `o3_siegel_pade_order_lt_unknowns`: for `m = 1` and `f = 1` no nonzero form of degree at most
`n` vanishes to order `n + 1`, so the order of vanishing cannot reach the number of unknowns.
-/

namespace PiTower.Staging.W27S1BSiegelPadeForms

noncomputable section

open scoped Polynomial PowerSeries

variable {K : Type*} [Field K] {m : ℕ}

/-- The linear form `R(P) = ∑ P_j f_j`, a power series at `0`. -/
def Rform (f : Fin m → K⟦X⟧) (P : Fin m → K[X]) : K⟦X⟧ :=
  ∑ j, (P j : K⟦X⟧) * f j

/-- `f = ∑ a_k X^k / fact(k)` is an `E`-function in the strict sense with rational coefficients:
`|a_k|` and a common denominator of `a_0, …, a_n` grow at most geometrically. -/
def IsEFunQ (f : ℚ⟦X⟧) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ C ^ (n + 1) ∧
    ∀ k ≤ n, ∃ z : ℤ, (d : ℚ) * ((k.factorial : ℚ) * PowerSeries.coeff k f) = z ∧
      |z| ≤ (C : ℤ) ^ (n + 1)

/- ### A common constant for finitely many `E`-functions -/

private theorem exists_uniform_bounds (f : Fin m → ℚ⟦X⟧) (hE : ∀ j, IsEFunQ (f j)) :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧
      (∀ j k, |(k.factorial : ℚ) * PowerSeries.coeff k (f j)| ≤ (C₀ : ℚ) ^ (k + 1)) ∧
      ∀ (j : Fin m) (N : ℕ), ∃ d : ℕ, 0 < d ∧ d ≤ C₀ ^ (N + 1) ∧
        ∀ k ≤ N, ∃ z : ℤ,
          (d : ℚ) * ((k.factorial : ℚ) * PowerSeries.coeff k (f j)) = z ∧
            |z| ≤ (C₀ : ℤ) ^ (N + 1) := by
  choose C hC using hE
  have hle : ∀ j, C j ≤ ∑ i, C i + 1 := fun j =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (C i)) (Finset.mem_univ j)).trans
      (Nat.le_succ _)
  refine ⟨∑ i, C i + 1, Nat.le_add_left 1 _, fun j k => ?_, fun j N => ?_⟩
  · obtain ⟨d, hd0, -, hz⟩ := hC j k
    obtain ⟨z, hz1, hz2⟩ := hz k le_rfl
    have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast hd0
    have h1 : |(k.factorial : ℚ) * PowerSeries.coeff k (f j)| ≤ |(z : ℚ)| := by
      rw [← hz1, abs_mul (d : ℚ), abs_of_nonneg (by positivity : (0 : ℚ) ≤ d)]
      exact le_mul_of_one_le_left (abs_nonneg _) hd1
    have h2 : |(z : ℚ)| ≤ (C j : ℚ) ^ (k + 1) := by exact_mod_cast hz2
    have h3 : (C j : ℚ) ≤ ((∑ i, C i + 1 : ℕ) : ℚ) := by exact_mod_cast hle j
    exact h1.trans (h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _))
  · obtain ⟨d, hd0, hd1, hz⟩ := hC j N
    refine ⟨d, hd0, hd1.trans (Nat.pow_le_pow_left (hle j) _), fun k hk => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := hz k hk
    have h3 : (C j : ℤ) ≤ ((∑ i, C i + 1 : ℕ) : ℤ) := by exact_mod_cast hle j
    exact ⟨z, hz1, hz2.trans (pow_le_pow_left₀ (Int.natCast_nonneg _) h3 _)⟩

/- ### The polynomials `∑ (fact(n)/fact(l)) c_l X^l` and their forms -/

/-- The polynomial `∑_{l ≤ n} (fact(n)/fact(l)) c_l X^l`. -/
private def padePoly (n : ℕ) (c : ℕ → ℤ) : ℤ[X] :=
  ∑ l ∈ Finset.range (n + 1),
    Polynomial.C ((n.descFactorial (n - l) : ℤ) * c l) * Polynomial.X ^ l

private theorem coeff_padePoly (n : ℕ) (c : ℕ → ℤ) (hc : ∀ l, n < l → c l = 0) (l : ℕ) :
    (padePoly n c).coeff l = (n.descFactorial (n - l) : ℤ) * c l := by
  rw [padePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have h1 : n < l := by
      have := Finset.mem_range.not.mp h
      omega
    rw [hc l h1, mul_zero]

private theorem natDegree_padePoly_le (n : ℕ) (c : ℕ → ℤ) : (padePoly n c).natDegree ≤ n := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
  have h1 := Finset.mem_range.mp hl
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem descFactorial_le_factorial (n k : ℕ) (hk : k ≤ n) :
    n.descFactorial k ≤ n.factorial := by
  have h := Nat.factorial_mul_descFactorial hk
  calc n.descFactorial k ≤ (n - k).factorial * n.descFactorial k :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ = n.factorial := h

private theorem cast_descFactorial (n l : ℕ) (hl : l ≤ n) :
    ((n.descFactorial (n - l) : ℕ) : ℚ) = (n.factorial : ℚ) / (l.factorial : ℚ) := by
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le n l)
  rw [Nat.sub_sub_self hl] at h
  have hl0 : (l.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  rw [eq_div_iff hl0, ← h]
  push_cast
  ring

private theorem pade_term (n ν l : ℕ) (hl : l ≤ ν) (cl : ℤ) (hc : n < l → cl = 0) (g : ℚ) :
    (((n.descFactorial (n - l) : ℤ) * cl : ℤ) : ℚ) * g =
      (n.factorial : ℚ) / (ν.factorial : ℚ) *
        ((ν.choose l : ℚ) * (cl : ℚ) * (((ν - l).factorial : ℚ) * g)) := by
  by_cases hln : n < l
  · rw [hc hln]
    simp
  · have h1 : (l.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    have h2 : ((ν - l).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (ν - l)
    have h3 : (ν.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero ν
    push_cast
    rw [cast_descFactorial n l (by omega), Nat.cast_choose ℚ hl]
    field_simp

private theorem coeff_padePoly_mul (n : ℕ) (c : ℕ → ℤ) (hc : ∀ l, n < l → c l = 0)
    (g : ℚ⟦X⟧) (ν : ℕ) :
    PowerSeries.coeff ν ((((padePoly n c).map (Int.castRingHom ℚ) : ℚ[X]) : ℚ⟦X⟧) * g) =
      (n.factorial : ℚ) / (ν.factorial : ℚ) * ∑ l ∈ Finset.range (ν + 1),
        (ν.choose l : ℚ) * (c l : ℚ) *
          (((ν - l).factorial : ℚ) * PowerSeries.coeff (ν - l) g) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a
      (((padePoly n c).map (Int.castRingHom ℚ) : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.coeff b g),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlν : l ≤ ν := by
    have := Finset.mem_range.mp hl
    omega
  rw [Polynomial.coeff_coe, Polynomial.coeff_map, coeff_padePoly n c hc, eq_intCast]
  exact pade_term n ν l hlν (c l) (hc l) _

private theorem coeff_Rform_pade (f : Fin m → ℚ⟦X⟧) (n : ℕ) (c : Fin m → ℕ → ℤ)
    (hc : ∀ j l, n < l → c j l = 0) (ν : ℕ) :
    PowerSeries.coeff ν (Rform f (fun j => (padePoly n (c j)).map (Int.castRingHom ℚ))) =
      (n.factorial : ℚ) / (ν.factorial : ℚ) * ∑ j, ∑ l ∈ Finset.range (ν + 1),
        (ν.choose l : ℚ) * (c j l : ℚ) *
          (((ν - l).factorial : ℚ) * PowerSeries.coeff (ν - l) (f j)) := by
  rw [Rform, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => coeff_padePoly_mul n (c j) (hc j) (f j) ν

private theorem abs_coeff_Rform_pade_le (f : Fin m → ℚ⟦X⟧) (C₀ : ℕ) (hC₀ : 1 ≤ C₀)
    (ha : ∀ j k, |(k.factorial : ℚ) * PowerSeries.coeff k (f j)| ≤ (C₀ : ℚ) ^ (k + 1))
    (n : ℕ) (c : Fin m → ℕ → ℤ) (hc : ∀ j l, n < l → c j l = 0) (Pb : ℕ)
    (hcb : ∀ j l, |c j l| ≤ (Pb : ℤ)) (ν : ℕ) :
    |PowerSeries.coeff ν (Rform f (fun j => (padePoly n (c j)).map (Int.castRingHom ℚ)))| ≤
      (n.factorial : ℚ) / (ν.factorial : ℚ) * ((m * 2 ^ ν * Pb * C₀ ^ (ν + 1) : ℕ) : ℚ) := by
  have hpos : (0 : ℚ) ≤ (n.factorial : ℚ) / (ν.factorial : ℚ) := by positivity
  rw [coeff_Rform_pade f n c hc ν, abs_mul, abs_of_nonneg hpos]
  refine mul_le_mul_of_nonneg_left ?_ hpos
  have hC₀' : (1 : ℚ) ≤ (C₀ : ℚ) := by exact_mod_cast hC₀
  have hterm : ∀ j, ∀ l ∈ Finset.range (ν + 1),
      |(ν.choose l : ℚ) * (c j l : ℚ) *
        (((ν - l).factorial : ℚ) * PowerSeries.coeff (ν - l) (f j))| ≤
      (ν.choose l : ℚ) * ((Pb : ℚ) * (C₀ : ℚ) ^ (ν + 1)) := by
    intro j l _
    rw [mul_assoc, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 : |(c j l : ℚ)| ≤ (Pb : ℚ) := by exact_mod_cast hcb j l
    have h2 : |((ν - l).factorial : ℚ) * PowerSeries.coeff (ν - l) (f j)| ≤
        (C₀ : ℚ) ^ (ν + 1) :=
      (ha j (ν - l)).trans (pow_le_pow_right₀ hC₀' (by omega))
    exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
  calc |∑ j, ∑ l ∈ Finset.range (ν + 1), (ν.choose l : ℚ) * (c j l : ℚ) *
          (((ν - l).factorial : ℚ) * PowerSeries.coeff (ν - l) (f j))|
      ≤ ∑ j, ∑ l ∈ Finset.range (ν + 1), |(ν.choose l : ℚ) * (c j l : ℚ) *
          (((ν - l).factorial : ℚ) * PowerSeries.coeff (ν - l) (f j))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _j : Fin m, ∑ l ∈ Finset.range (ν + 1),
          (ν.choose l : ℚ) * ((Pb : ℚ) * (C₀ : ℚ) ^ (ν + 1)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l hl => hterm j l hl
    _ = ((m * 2 ^ ν * Pb * C₀ ^ (ν + 1) : ℕ) : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul,
          ← Nat.cast_sum, Nat.sum_range_choose, nsmul_eq_mul]
        push_cast
        ring

/- ### Reindexing a truncated sum -/

private theorem sum_range_eq_sum_fin (n ν : ℕ) (h y : ℕ → ℚ) (hy : ∀ l, n < l → y l = 0) :
    ∑ l ∈ Finset.range (ν + 1), h l * y l =
      ∑ l : Fin (n + 1), if (l : ℕ) ≤ ν then h l * y l else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ ν then h l * y l else 0) (n + 1),
    ← Finset.sum_filter]
  have h1 : ∑ l ∈ Finset.range (ν + 1), h l * y l =
      ∑ l ∈ (Finset.range (ν + 1)).filter (fun l => l ≤ n), h l * y l := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · rfl
    · rw [hy l (by omega), mul_zero]
  rw [h1]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/- ### The box principle for the vanishing conditions -/

private theorem exists_siegel_solution (m s u n : ℕ) (hn : n = s * u) (hm : 1 ≤ m)
    (hs : 1 ≤ s) (hu : 1 ≤ u) (zi : Fin m → ℕ → ℤ) (Z : ℕ) (hZ : 1 ≤ Z)
    (hzi : ∀ j k, k ≤ m * n → |zi j k| ≤ (Z : ℤ)) :
    ∃ x : Fin m × Fin (n + 1) → ℤ, (∃ jl, x jl ≠ 0) ∧
      (∀ jl, |x jl| ≤ (((m * (n + 1) * (2 ^ (m * n) * Z)) ^ (m * s) : ℕ) : ℤ)) ∧
      ∀ ν : ℕ, ν < m * n - u →
        ∑ j : Fin m, ∑ l : Fin (n + 1),
          (if (l : ℕ) ≤ ν then (ν.choose l : ℤ) * zi j (ν - l) * x (j, l) else 0) = 0 := by
  classical
  let A : Fin (m * n - u) → Fin m × Fin (n + 1) → ℤ := fun i jl =>
    if (jl.2 : ℕ) ≤ (i : ℕ) then ((i : ℕ).choose jl.2 : ℤ) * zi jl.1 ((i : ℕ) - jl.2) else 0
  have hA : ∀ i jl, |A i jl| ≤ ((2 ^ (m * n) * Z : ℕ) : ℤ) := by
    intro i jl
    have hi := i.isLt
    simp only [A]
    split_ifs with h
    · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      push_cast
      have h1 : (((i : ℕ).choose jl.2 : ℕ) : ℤ) ≤ 2 ^ (m * n) := by
        have h0 := (Nat.choose_le_two_pow (i : ℕ) jl.2).trans
          (Nat.pow_le_pow_right (by norm_num) (show (i : ℕ) ≤ m * n by omega))
        exact_mod_cast h0
      have h2 := hzi jl.1 ((i : ℕ) - jl.2) (by omega)
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    · rw [abs_zero]
      positivity
  have hcardκ : Fintype.card (Fin m × Fin (n + 1)) = m * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcardι : Fintype.card (Fin (m * n - u)) = m * n - u := Fintype.card_fin _
  have hK1 : 1 ≤ m * (n + 1) * (2 ^ (m * n) * Z) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmn : m * n = m * s * u := by rw [hn, mul_assoc]
  have hule : u ≤ m * n := by
    rw [hmn]
    exact Nat.le_mul_of_pos_left u (Nat.mul_pos hm hs)
  have hcount : (Fintype.card (Fin m × Fin (n + 1)) * (2 ^ (m * n) * Z) *
        (m * (n + 1) * (2 ^ (m * n) * Z)) ^ (m * s) + 1) ^ Fintype.card (Fin (m * n - u)) <
      ((m * (n + 1) * (2 ^ (m * n) * Z)) ^ (m * s) + 1) ^
        Fintype.card (Fin m × Fin (n + 1)) := by
    rw [hcardκ, hcardι]
    have hle : m * n - u ≤ m * (n + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    refine PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hK1 hle ?_
    have he : m * (n + 1) - (m * n - u) = m + u := by
      rw [Nat.mul_add, mul_one]
      omega
    rw [he]
    have hexp : m * n - u ≤ m * s * (m + u) := by
      rw [Nat.mul_add, ← hmn]
      omega
    calc (m * (n + 1) * (2 ^ (m * n) * Z)) ^ (m * n - u)
        ≤ (m * (n + 1) * (2 ^ (m * n) * Z)) ^ (m * s * (m + u)) :=
          Nat.pow_le_pow_right hK1 hexp
      _ = ((m * (n + 1) * (2 ^ (m * n) * Z)) ^ (m * s)) ^ (m + u) := pow_mul _ _ _
      _ < ((m * (n + 1) * (2 ^ (m * n) * Z)) ^ (m * s) + 1) ^ (m + u) :=
          Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
  obtain ⟨x, hx0, hxb, hxeq⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A _ _ hA hcount
  refine ⟨x, hx0, hxb, fun ν hν => ?_⟩
  have h := hxeq ⟨ν, hν⟩
  rw [Fintype.sum_prod_type] at h
  have e : ∀ (j : Fin m) (l : Fin (n + 1)),
      (if (l : ℕ) ≤ ν then (ν.choose l : ℤ) * zi j (ν - l) * x (j, l) else 0) =
        A ⟨ν, hν⟩ (j, l) * x (j, l) := by
    intro j l
    simp only [A]
    split_ifs
    · rfl
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => e j l]
  exact h

/- ### Constants -/

/-- The bound for the coefficients `d_j x_{j,l}` produced by the box principle. -/
private def Pbound (m s C₀ u : ℕ) : ℕ :=
  C₀ ^ (m * (s * u) + 1) *
    (m * (s * u + 1) * (2 ^ (m * (s * u)) * C₀ ^ (m * (s * u) + 1))) ^ (m * s)

private theorem Pbound_le (m s C₀ u : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) (hC₀ : 1 ≤ C₀)
    (hu : 1 ≤ u) :
    Pbound m s C₀ u ≤ ((2 * C₀) ^ (2 * m + 5 * m * (m * s))) ^ (s * u) := by
  obtain ⟨n, hn⟩ : ∃ n, n = s * u := ⟨_, rfl⟩
  rw [Pbound, ← hn]
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact Nat.mul_pos hs hu
  have hG0 : 0 < 2 * C₀ := by omega
  have hmn1 : m ≤ m * n := Nat.le_mul_of_pos_right m hn1
  have h1 : m * (n + 1) ≤ (2 * C₀) ^ (2 * (m * n)) :=
    calc m * (n + 1) ≤ 2 ^ (m * (n + 1)) := Nat.lt_two_pow_self.le
      _ ≤ (2 * C₀) ^ (m * (n + 1)) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * C₀) ^ (2 * (m * n)) :=
          Nat.pow_le_pow_right hG0 (by rw [Nat.mul_add, mul_one]; omega)
  have h2 : 2 ^ (m * n) ≤ (2 * C₀) ^ (m * n) := Nat.pow_le_pow_left (by omega) _
  have h3 : C₀ ^ (m * n + 1) ≤ (2 * C₀) ^ (2 * (m * n)) :=
    calc C₀ ^ (m * n + 1) ≤ (2 * C₀) ^ (m * n + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * C₀) ^ (2 * (m * n)) :=
          Nat.pow_le_pow_right hG0 (by have := Nat.mul_pos hm hn1; omega)
  have hK : m * (n + 1) * (2 ^ (m * n) * C₀ ^ (m * n + 1)) ≤ (2 * C₀) ^ (5 * (m * n)) :=
    calc m * (n + 1) * (2 ^ (m * n) * C₀ ^ (m * n + 1))
        ≤ (2 * C₀) ^ (2 * (m * n)) * ((2 * C₀) ^ (m * n) * (2 * C₀) ^ (2 * (m * n))) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
      _ = (2 * C₀) ^ (5 * (m * n)) := by
          rw [← pow_add, ← pow_add]
          congr 1
          ring
  calc C₀ ^ (m * n + 1) * (m * (n + 1) * (2 ^ (m * n) * C₀ ^ (m * n + 1))) ^ (m * s)
      ≤ (2 * C₀) ^ (2 * (m * n)) * ((2 * C₀) ^ (5 * (m * n))) ^ (m * s) :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left hK _)
    _ = ((2 * C₀) ^ (2 * m + 5 * m * (m * s))) ^ n := by
        rw [← pow_mul, ← pow_add, ← pow_mul]
        congr 1
        ring

/- ### The construction -/

private theorem pade_core (hm : 1 ≤ m) (f : Fin m → ℚ⟦X⟧) (C₀ : ℕ) (hC₀ : 1 ≤ C₀)
    (ha : ∀ j k, |(k.factorial : ℚ) * PowerSeries.coeff k (f j)| ≤ (C₀ : ℚ) ^ (k + 1))
    (hden : ∀ (j : Fin m) (N : ℕ), ∃ d : ℕ, 0 < d ∧ d ≤ C₀ ^ (N + 1) ∧
      ∀ k ≤ N, ∃ z : ℤ,
        (d : ℚ) * ((k.factorial : ℚ) * PowerSeries.coeff k (f j)) = z ∧
          |z| ≤ (C₀ : ℤ) ^ (N + 1))
    (s : ℕ) (hs : 1 ≤ s) (u : ℕ) (hu : 1 ≤ u) :
    ∃ P : Fin m → ℤ[X], P ≠ 0 ∧ (∀ j, (P j).natDegree ≤ s * u) ∧
      (∀ j l, |(P j).coeff l| ≤ ((s * u).factorial : ℤ) * ((Pbound m s C₀ u : ℕ) : ℤ)) ∧
      (PowerSeries.X : ℚ⟦X⟧) ^ (m * (s * u) - u) ∣
        Rform f (fun j => (P j).map (Int.castRingHom ℚ)) ∧
      ∀ ν : ℕ, |PowerSeries.coeff ν (Rform f (fun j => (P j).map (Int.castRingHom ℚ)))| ≤
        ((s * u).factorial : ℚ) / (ν.factorial : ℚ) *
          ((m * 2 ^ ν * Pbound m s C₀ u * C₀ ^ (ν + 1) : ℕ) : ℚ) := by
  classical
  choose d hd0 hdle hz using fun j => hden j (m * (s * u))
  let zi : Fin m → ℕ → ℤ := fun j k =>
    ⌊(d j : ℚ) * ((k.factorial : ℚ) * PowerSeries.coeff k (f j))⌋
  have hzi_int : ∀ j k, k ≤ m * (s * u) → ∃ z : ℤ, zi j k = z ∧
      (d j : ℚ) * ((k.factorial : ℚ) * PowerSeries.coeff k (f j)) = z ∧
        |z| ≤ (C₀ : ℤ) ^ (m * (s * u) + 1) := by
    intro j k hk
    obtain ⟨z, hz1, hz2⟩ := hz j k hk
    refine ⟨z, ?_, hz1, hz2⟩
    simp only [zi]
    rw [hz1, Int.floor_intCast]
  have hzi_eq : ∀ j k, k ≤ m * (s * u) →
      ((zi j k : ℤ) : ℚ) = (d j : ℚ) * ((k.factorial : ℚ) * PowerSeries.coeff k (f j)) := by
    intro j k hk
    obtain ⟨z, h1, h2, -⟩ := hzi_int j k hk
    rw [h1, h2]
  have hzi_le : ∀ j k, k ≤ m * (s * u) →
      |zi j k| ≤ ((C₀ ^ (m * (s * u) + 1) : ℕ) : ℤ) := by
    intro j k hk
    obtain ⟨z, h1, -, h3⟩ := hzi_int j k hk
    rw [h1]
    exact_mod_cast h3
  obtain ⟨x, hx0, hxb, hxeq⟩ := exists_siegel_solution m s u (s * u) rfl hm hs hu zi
    (C₀ ^ (m * (s * u) + 1)) (Nat.one_le_pow _ _ hC₀) hzi_le
  let xe : Fin m → ℕ → ℤ := fun j l => if h : l < s * u + 1 then x (j, ⟨l, h⟩) else 0
  let c : Fin m → ℕ → ℤ := fun j l => (d j : ℤ) * xe j l
  have hxe0 : ∀ j l, s * u < l → xe j l = 0 := by
    intro j l hl
    have hl' : ¬ l < s * u + 1 := by omega
    simp only [xe, hl', ↓reduceDIte]
  have hxefin : ∀ (j : Fin m) (l : Fin (s * u + 1)), xe j l = x (j, l) := by
    intro j l
    simp only [xe, l.isLt, ↓reduceDIte, Fin.eta]
  have hxeb : ∀ j l, |xe j l| ≤
      (((m * (s * u + 1) * (2 ^ (m * (s * u)) * C₀ ^ (m * (s * u) + 1))) ^ (m * s) : ℕ) : ℤ) := by
    intro j l
    by_cases hl : l < s * u + 1
    · simp only [xe, hl, ↓reduceDIte]
      exact hxb _
    · simp only [xe, hl, ↓reduceDIte, abs_zero]
      positivity
  have hc0 : ∀ j l, s * u < l → c j l = 0 := by
    intro j l hl
    simp only [c, hxe0 j l hl, mul_zero]
  have hcb : ∀ j l, |c j l| ≤ ((Pbound m s C₀ u : ℕ) : ℤ) := by
    intro j l
    simp only [c]
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Pbound, Nat.cast_mul]
    have h1 : ((d j : ℕ) : ℤ) ≤ ((C₀ ^ (m * (s * u) + 1) : ℕ) : ℤ) := by exact_mod_cast hdle j
    exact mul_le_mul h1 (hxeb j l) (abs_nonneg _) (Int.natCast_nonneg _)
  refine ⟨fun j => padePoly (s * u) (c j), ?_, fun j => natDegree_padePoly_le _ _, ?_, ?_,
    abs_coeff_Rform_pade_le f C₀ hC₀ ha (s * u) c hc0 _ hcb⟩
  · obtain ⟨⟨j, l⟩, hjl⟩ := hx0
    intro h0
    have h1 : (padePoly (s * u) (c j)).coeff l = 0 := by
      have h2 := congrFun h0 j
      simp only [Pi.zero_apply] at h2
      rw [h2, Polynomial.coeff_zero]
    rw [coeff_padePoly _ _ (hc0 j)] at h1
    have hdf : (((s * u).descFactorial (s * u - l) : ℕ) : ℤ) ≠ 0 := by
      have h3 : (s * u).descFactorial (s * u - l) ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
        omega
      exact_mod_cast h3
    have hdj : ((d j : ℕ) : ℤ) ≠ 0 := by
      have := hd0 j
      exact_mod_cast this.ne'
    rcases mul_eq_zero.mp h1 with h | h
    · exact hdf h
    · rcases mul_eq_zero.mp h with h | h
      · exact hdj h
      · rw [hxefin j l] at h
        exact hjl h
  · intro j l
    rw [coeff_padePoly _ _ (hc0 j), abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    have h1 : (((s * u).descFactorial (s * u - l) : ℕ) : ℤ) ≤ ((s * u).factorial : ℤ) := by
      exact_mod_cast descFactorial_le_factorial (s * u) (s * u - l) (Nat.sub_le _ _)
    exact mul_le_mul h1 (hcb j l) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [PowerSeries.X_pow_dvd_iff]
    intro ν hν
    rw [coeff_Rform_pade f (s * u) c hc0 ν]
    have hule : u ≤ m * (s * u) := by
      rw [← mul_assoc]
      exact Nat.le_mul_of_pos_left u (Nat.mul_pos hm hs)
    have key : ∀ j : Fin m, ∑ l ∈ Finset.range (ν + 1), (ν.choose l : ℚ) * (c j l : ℚ) *
          (((ν - l).factorial : ℚ) * PowerSeries.coeff (ν - l) (f j)) =
        ((∑ l : Fin (s * u + 1),
          (if (l : ℕ) ≤ ν then (ν.choose l : ℤ) * zi j (ν - l) * x (j, l) else 0) : ℤ) : ℚ) := by
      intro j
      have e1 : ∀ l ∈ Finset.range (ν + 1), (ν.choose l : ℚ) * (c j l : ℚ) *
          (((ν - l).factorial : ℚ) * PowerSeries.coeff (ν - l) (f j)) =
          ((ν.choose l : ℚ) * ((d j : ℚ) *
            (((ν - l).factorial : ℚ) * PowerSeries.coeff (ν - l) (f j)))) * (xe j l : ℚ) := by
        intro l _
        simp only [c]
        push_cast
        ring
      rw [Finset.sum_congr rfl e1, sum_range_eq_sum_fin (s * u) ν
        (fun l => (ν.choose l : ℚ) * ((d j : ℚ) *
          (((ν - l).factorial : ℚ) * PowerSeries.coeff (ν - l) (f j))))
        (fun l => (xe j l : ℚ)) (fun l hl => by rw [hxe0 j l hl, Int.cast_zero]),
        Int.cast_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with hl
      · rw [hxefin j l]
        push_cast
        rw [hzi_eq j (ν - l) (by omega)]
      · rw [Int.cast_zero]
    rw [Finset.sum_congr rfl (fun j _ => key j), ← Int.cast_sum, hxeq ν hν, Int.cast_zero,
      mul_zero]

/-- **Siegel's auxiliary forms.** For strict `E`-functions `f_1, …, f_m` with rational
coefficients and `s ≥ 1` there is a constant `C` such that for every `u ≥ 1`, with `n = s u`,
there are integer polynomials `P_j`, not all zero, of degree at most `n` and height at most
`fact(n) C^n`, whose form `∑ P_j f_j` vanishes at `0` to order `m n - u` and has `ν`-th coefficient
bounded by `fact(n) C^(n + ν) / fact(ν)`. -/
theorem siegel_pade_forms {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℚ⟦X⟧) (hE : ∀ j, IsEFunQ (f j))
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, ∀ u : ℕ, 1 ≤ u → ∃ P : Fin m → ℤ[X], P ≠ 0 ∧
      (∀ j, (P j).natDegree ≤ s * u) ∧
      (∀ j l, |(P j).coeff l| ≤ ((s * u).factorial : ℤ) * (C : ℤ) ^ (s * u)) ∧
      (PowerSeries.X : ℚ⟦X⟧) ^ (m * (s * u) - u) ∣
        Rform f (fun j => (P j).map (Int.castRingHom ℚ)) ∧
      ∀ ν : ℕ, |PowerSeries.coeff ν (Rform f (fun j => (P j).map (Int.castRingHom ℚ)))| ≤
        ((s * u).factorial : ℚ) * (C : ℚ) ^ (s * u + ν) / (ν.factorial : ℚ) := by
  obtain ⟨C₀, hC₀, ha, hden⟩ := exists_uniform_bounds f hE
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = (2 * C₀) ^ (2 * m + 5 * m * (m * s)) := ⟨_, rfl⟩
  have hC₂pos : 1 ≤ C₂ := by
    rw [hC₂]
    exact Nat.one_le_pow _ _ (by omega)
  have hmC : 1 ≤ m * C₀ := Nat.mul_pos hm hC₀
  refine ⟨m * C₀ * C₂ * (2 * C₀), fun u hu => ?_⟩
  obtain ⟨P, hP0, hdeg, hht, hvan, htail⟩ := pade_core hm f C₀ hC₀ ha hden s hs u hu
  have hPb : Pbound m s C₀ u ≤ C₂ ^ (s * u) := by
    rw [hC₂]
    exact Pbound_le m s C₀ u hm hs hC₀ hu
  have hn0 : s * u ≠ 0 := (Nat.mul_pos hs hu).ne'
  have hCC : C₂ * (m * C₀) ≤ m * C₀ * C₂ * (2 * C₀) := by
    rw [mul_comm C₂ (m * C₀)]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hGC : 2 * C₀ ≤ m * C₀ * C₂ * (2 * C₀) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hmC hC₂pos)
  have hC₂C : C₂ ≤ m * C₀ * C₂ * (2 * C₀) :=
    (Nat.le_mul_of_pos_right C₂ hmC).trans hCC
  refine ⟨P, hP0, hdeg, fun j l => (hht j l).trans ?_, hvan, fun ν => (htail ν).trans ?_⟩
  · have h1 : ((Pbound m s C₀ u : ℕ) : ℤ) ≤ ((m * C₀ * C₂ * (2 * C₀) : ℕ) : ℤ) ^ (s * u) := by
      exact_mod_cast hPb.trans (Nat.pow_le_pow_left hC₂C _)
    exact mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg _)
  · have h2 : m * 2 ^ ν * Pbound m s C₀ u * C₀ ^ (ν + 1) ≤
        (m * C₀ * C₂ * (2 * C₀)) ^ (s * u + ν) :=
      calc m * 2 ^ ν * Pbound m s C₀ u * C₀ ^ (ν + 1)
          = Pbound m s C₀ u * (m * C₀) * (2 * C₀) ^ ν := by
            rw [mul_pow, pow_succ]
            ring
        _ ≤ C₂ ^ (s * u) * (m * C₀) ^ (s * u) * (m * C₀ * C₂ * (2 * C₀)) ^ ν :=
            Nat.mul_le_mul (Nat.mul_le_mul hPb (Nat.le_self_pow hn0 _))
              (Nat.pow_le_pow_left hGC ν)
        _ = (C₂ * (m * C₀)) ^ (s * u) * (m * C₀ * C₂ * (2 * C₀)) ^ ν := by ring
        _ ≤ (m * C₀ * C₂ * (2 * C₀)) ^ (s * u) * (m * C₀ * C₂ * (2 * C₀)) ^ ν :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hCC _)
        _ = (m * C₀ * C₂ * (2 * C₀)) ^ (s * u + ν) := (pow_add _ _ _).symm
    have h3 : ((m * 2 ^ ν * Pbound m s C₀ u * C₀ ^ (ν + 1) : ℕ) : ℚ) ≤
        ((m * C₀ * C₂ * (2 * C₀) : ℕ) : ℚ) ^ (s * u + ν) := by exact_mod_cast h2
    have hν0 : (0 : ℚ) < (ν.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos ν
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) hν0.le

/- ### Control -/

/-- True negative: for `m = 1` and `f = 1` a nonzero form of degree at most `n` cannot vanish to
order `n + 1`. So the order of vanishing in `siegel_pade_forms` cannot reach the number
`m (n + 1)` of unknown coefficients; the construction stays `m + u` below it. -/
theorem o3_siegel_pade_order_lt_unknowns (n : ℕ) (P : Fin 1 → ℤ[X]) (hP : P ≠ 0)
    (hdeg : ∀ j, (P j).natDegree ≤ n) :
    ¬ (PowerSeries.X : ℚ⟦X⟧) ^ (n + 1) ∣
      Rform (fun _ : Fin 1 => (1 : ℚ⟦X⟧)) (fun j => (P j).map (Int.castRingHom ℚ)) := by
  intro h
  rw [PowerSeries.X_pow_dvd_iff] at h
  apply hP
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  ext l
  rw [Pi.zero_apply, Polynomial.coeff_zero]
  by_cases hl : l < n + 1
  · have h1 := h l hl
    rw [Rform, Fin.sum_univ_one, mul_one, Polynomial.coeff_coe, Polynomial.coeff_map,
      eq_intCast] at h1
    exact_mod_cast h1
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg 0) (by omega))

end

end PiTower.Staging.W27S1BSiegelPadeForms
