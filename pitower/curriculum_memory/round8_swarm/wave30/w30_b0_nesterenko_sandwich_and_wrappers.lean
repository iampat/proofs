import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
# A sandwich linear independence criterion and the Ball-Rivoal final statements

Staging module of Strike 4A (Wave 30, node B0).  `Library` mode, bearing `none` on the primary
target of the project.

Part 1, the criterion.  Integer linear forms `L_n` in real numbers `ξ_j` with heights at most
`C β^n` and `c₁ α₁^n ≤ |L_n(ξ)| ≤ c₂ α₂^n` eventually, where `0 < α₁ ≤ α₂ < 1 < β`, force

  `β / α₁ ≤ (β α₂ / α₁) ^ d`,      `d = dim_ℚ span(ξ_j)`,

that is `d ≥ log(β / α₁) / log(β α₂ / α₁)`.  This is the linear independence criterion of
Nesterenko (1985) in the form with separate lower and upper rates; no limit of
`|L_n(ξ)|^(1/n)` is assumed.  The proof uses only Dirichlet's pigeonhole principle.

* `dirichlet_simultaneous`: simultaneous approximation, `1 ≤ q ≤ H^m` and `|q x_i - p_i| < 1/H`.
* `sandwich_core`: the criterion for `s + 1` numbers with a nonzero first entry, in the form
  `1 ≤ (β / α₁)^s α₂^(s + 1)`.  Given the Dirichlet point `(q, p)` for the ratios `θ_j / θ_0`,
  the index `n` is chosen after `q`, with `(β / α₁)^n ≤ κ₁ q H < (β / α₁)^(n + 1)`.  The integer
  `L_n(p)` is then nonzero and of absolute value less than one.
* `sandwich_rank`: the criterion for the rank, by passing to a basis of the rational span and
  clearing denominators.
* `o3_sandwich_lower_bound_needed` (O3): the lower bound on `|L_n(ξ)|` cannot be dropped.

Part 2, the wrappers.  `zetaR i` is the real series `∑ 1 / (k + 1)^i`, and `RankGrowth` says
that the rank of `1, ζ(3), ζ(5), …, ζ(2s + 1)` over `ℚ` is unbounded.  `RankGrowth` is an
explicit hypothesis here, not a result of this module.

* `riemannZeta_natCast_eq_zetaR`: `riemannZeta i = zetaR i` for natural `i ≥ 2`.
* `infinite_irrational_of_rank_unbounded`: unbounded rank of `1, x_0, x_1, …` gives infinitely
  many irrational `x_j`.
* `infinite_irrational_zetaR_odd`, `infinite_irrational_at_odd_of_rankGrowth`,
  `finrank_riemannZeta_odd_unbounded`: the three final statements as consequences of
  `RankGrowth`.
-/

namespace PiTower.Staging.W30B0NesterenkoSandwichAndWrappers

open Filter Finset

/-- Dirichlet's simultaneous approximation theorem: for real numbers `x_1, …, x_m` and a positive
integer `H` there is `1 ≤ q ≤ H^m` with every `q x_i` within `1/H` of an integer. -/
theorem dirichlet_simultaneous {m : ℕ} (x : Fin m → ℝ) {H : ℕ} (hH : 0 < H) :
    ∃ q : ℕ, 0 < q ∧ q ≤ H ^ m ∧ ∃ p : Fin m → ℤ, ∀ i, |(q : ℝ) * x i - p i| < 1 / (H : ℝ) := by
  classical
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  let cell : Fin (H ^ m + 1) → (Fin m → Fin H) := fun q i =>
    ⟨⌊Int.fract ((q.1 : ℝ) * x i) * H⌋₊, by
      have h1 := Int.fract_lt_one ((q.1 : ℝ) * x i)
      rw [Nat.floor_lt (by positivity)]
      nlinarith⟩
  obtain ⟨q₁, q₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell (by simp)
  wlog hlt : q₁ < q₂ generalizing q₁ q₂
  · exact this q₂ q₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hlt' : q₁.1 < q₂.1 := hlt
  refine ⟨q₂.1 - q₁.1, by omega, ?_,
    fun i => ⌊(q₂.1 : ℝ) * x i⌋ - ⌊(q₁.1 : ℝ) * x i⌋, fun i => ?_⟩
  · have := q₂.2
    omega
  · have hcell : ⌊Int.fract ((q₁.1 : ℝ) * x i) * H⌋₊ = ⌊Int.fract ((q₂.1 : ℝ) * x i) * H⌋₊ := by
      have := congrFun heq i
      exact congrArg Fin.val this
    set a := Int.fract ((q₁.1 : ℝ) * x i) * H with ha
    set b := Int.fract ((q₂.1 : ℝ) * x i) * H with hb
    have ha0 : 0 ≤ a := mul_nonneg (Int.fract_nonneg _) hHr.le
    have hb0 : 0 ≤ b := mul_nonneg (Int.fract_nonneg _) hHr.le
    have hab : |b - a| < 1 := by
      have h1 := Nat.floor_le ha0
      have h2 := Nat.lt_floor_add_one a
      have h3 := Nat.floor_le hb0
      have h4 := Nat.lt_floor_add_one b
      rw [hcell] at h1 h2
      rw [abs_lt]
      constructor <;> linarith
    have hkey : ((q₂.1 - q₁.1 : ℕ) : ℝ) * x i
        - ((⌊(q₂.1 : ℝ) * x i⌋ - ⌊(q₁.1 : ℝ) * x i⌋ : ℤ) : ℝ) = (b - a) / H := by
      rw [Nat.cast_sub hlt'.le, ha, hb]
      have e1 := Int.self_sub_floor ((q₁.1 : ℝ) * x i)
      have e2 := Int.self_sub_floor ((q₂.1 : ℝ) * x i)
      push_cast
      field_simp
      rw [← e1, ← e2]
      ring
    rw [hkey, abs_div, abs_of_pos hHr]
    exact div_lt_div_of_pos_right hab hHr

/-- Core of the sandwich criterion: `s + 1` real numbers, the first one nonzero.  No linear
independence is assumed; the conclusion is stated for the number of entries. -/
theorem sandwich_core {s : ℕ} (θ : Fin (s + 1) → ℝ) (hθ : θ 0 ≠ 0) (l : ℕ → Fin (s + 1) → ℤ)
    {α₁ α₂ β C c₁ c₂ : ℝ} (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ < 1) (hβ : 1 < β)
    (hC : 0 < C) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hl : ∀ᶠ n in atTop, ∀ j, |(l n j : ℝ)| ≤ C * β ^ n)
    (hlo : ∀ᶠ n in atTop, c₁ * α₁ ^ n ≤ |∑ j, (l n j : ℝ) * θ j|)
    (hhi : ∀ᶠ n in atTop, |∑ j, (l n j : ℝ) * θ j| ≤ c₂ * α₂ ^ n) :
    1 ≤ (β / α₁) ^ s * α₂ ^ (s + 1) := by
  by_contra hcon
  rw [not_le] at hcon
  have hα₂0 : 0 < α₂ := lt_of_lt_of_le hα₁ hα₁₂
  have hy : 1 < β / α₁ := by
    rw [lt_div_iff₀ hα₁]
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (β / α₁) ^ s * α₂ ^ (s + 1) := ⟨_, rfl⟩
  rw [← hρ] at hcon
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  obtain ⟨t, ht⟩ : ∃ t, t = |θ 0| := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact abs_pos.mpr hθ
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁, κ₁ = c₁ / (2 * (s + 1) * C * t) := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂, κ₂ = 3 * c₂ / (2 * t) := ⟨_, rfl⟩
  have hκ₁0 : 0 < κ₁ := by rw [hκ₁]; positivity
  have hκ₂0 : 0 < κ₂ := by rw [hκ₂]; positivity
  have hκ₁' : κ₁ * (2 * (s + 1) * C * t) = c₁ := by rw [hκ₁]; field_simp
  obtain ⟨K, hK⟩ : ∃ K, K = κ₂ ^ (s + 1) * (β / α₁) ^ s / κ₁ ^ s := ⟨_, rfl⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, K * ρ ^ n < 1 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hcon).const_mul K
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds one_pos)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hl.and (hlo.and (hhi.and hsmall)))
  obtain ⟨H, hH⟩ := exists_nat_ge (max 1 ((β / α₁) ^ (N₀ + 1) / κ₁))
  have hH1 : (1 : ℝ) ≤ H := le_trans (le_max_left _ _) hH
  have hHr : (0 : ℝ) < H := lt_of_lt_of_le one_pos hH1
  have hHpos : 0 < H := by exact_mod_cast hHr
  have hH2 : (β / α₁) ^ (N₀ + 1) ≤ κ₁ * H := by
    have h := le_trans (le_max_right _ _) hH
    rwa [div_le_iff₀ hκ₁0, mul_comm] at h
  obtain ⟨q, hq0, hqH, p', hp'⟩ :=
    dirichlet_simultaneous (fun i : Fin s => θ i.succ / θ 0) hHpos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hqr : (0 : ℝ) < q := lt_of_lt_of_le one_pos hq1
  obtain ⟨X, hX⟩ : ∃ X, X = κ₁ * q * H := ⟨_, rfl⟩
  have hκH : κ₁ * H ≤ X := by
    rw [hX]
    nlinarith [mul_pos hκ₁0 hHr]
  have hX1 : 1 ≤ X := le_trans (le_trans (one_le_pow₀ hy.le) hH2) hκH
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hX1 hy
  have hnN : N₀ ≤ n := by
    have h : (β / α₁) ^ (N₀ + 1) < (β / α₁) ^ (n + 1) :=
      lt_of_le_of_lt (le_trans hH2 hκH) hn2
    have := (pow_lt_pow_iff_right₀ hy).mp h
    omega
  obtain ⟨hln, hlon, hhin, hsn⟩ := hN₀ n hnN
  -- the integer value of the form at the Dirichlet point
  obtain ⟨p, hp⟩ : ∃ p : Fin (s + 1) → ℤ, p = Fin.cons (q : ℤ) p' := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = ∑ j, l n j * p j := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∑ j, (l n j : ℝ) * θ j := ⟨_, rfl⟩
  obtain ⟨Er, hEr⟩ : ∃ Er : ℝ, Er = ∑ j, (l n j : ℝ) * ((p j : ℝ) - q * (θ j / θ 0)) := ⟨_, rfl⟩
  rw [← hL] at hlon hhin
  have hdecomp : (z : ℝ) = (q / θ 0) * L + Er := by
    rw [hz, hL, hEr]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  have hE : |Er| ≤ (s + 1) * (C * β ^ n) / H := by
    rw [hEr]
    calc |∑ j, (l n j : ℝ) * ((p j : ℝ) - q * (θ j / θ 0))|
        ≤ ∑ j, |(l n j : ℝ) * ((p j : ℝ) - q * (θ j / θ 0))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (s + 1), (C * β ^ n) * (1 / H) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          refine mul_le_mul (hln j) ?_ (abs_nonneg _) (by positivity)
          refine Fin.cases ?_ (fun i => ?_) j
          · have h0 : ((p 0 : ℤ) : ℝ) - q * (θ 0 / θ 0) = 0 := by
              rw [hp, div_self hθ]
              simp
            rw [h0, abs_zero]
            positivity
          · have h1 : ((p i.succ : ℤ) : ℝ) - q * (θ i.succ / θ 0)
                = -((q : ℝ) * (θ i.succ / θ 0) - p' i) := by
              rw [hp]
              simp
            rw [h1, abs_neg]
            exact (hp' i).le
      _ = (s + 1) * (C * β ^ n) / H := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  -- (a) the error is at most half of the main term
  have hβn : β ^ n ≤ X * α₁ ^ n := by
    have h := hn1
    rwa [div_pow, div_le_iff₀ (pow_pos hα₁ n)] at h
  have hEhalf : (s + 1) * (C * β ^ n) / H ≤ q * (c₁ * α₁ ^ n) / (2 * t) := by
    rw [div_le_div_iff₀ hHr (by positivity)]
    have h1 : (2 * (s + 1) * C * t) * β ^ n ≤ (2 * (s + 1) * C * t) * (X * α₁ ^ n) :=
      mul_le_mul_of_nonneg_left hβn (by positivity)
    have h2 : (2 * (s + 1) * C * t) * (X * α₁ ^ n) = c₁ * q * H * α₁ ^ n := by
      rw [hX, ← hκ₁']
      ring
    nlinarith
  have hmain : |(q / θ 0) * L| = q / t * |L| := by
    rw [abs_mul, abs_div, ← ht, abs_of_pos hqr]
  have hqt : 0 < (q : ℝ) / t := div_pos hqr ht0
  -- (b) the integer is nonzero
  have hzlow : 0 < |(z : ℝ)| := by
    have h1 : q / t * |L| - |Er| ≤ |(z : ℝ)| := by
      rw [hdecomp, ← hmain]
      have := abs_sub_abs_le_abs_sub ((q / θ 0) * L) (-Er)
      rw [abs_neg, sub_neg_eq_add] at this
      exact this
    have h2 : q / t * (c₁ * α₁ ^ n) ≤ q / t * |L| := mul_le_mul_of_nonneg_left hlon hqt.le
    have h3 : q * (c₁ * α₁ ^ n) / (2 * t) = q / t * (c₁ * α₁ ^ n) / 2 := by
      field_simp
    have h4 : 0 < q / t * (c₁ * α₁ ^ n) := by positivity
    linarith [le_trans hE hEhalf]
  -- (c) the integer is smaller than one
  have hzup : |(z : ℝ)| ≤ κ₂ * q * α₂ ^ n := by
    have h1 : |(z : ℝ)| ≤ q / t * |L| + |Er| := by
      rw [hdecomp, ← hmain]
      exact abs_add_le _ _
    have h2 : q / t * (c₁ * α₁ ^ n) ≤ q / t * |L| := mul_le_mul_of_nonneg_left hlon hqt.le
    have h3 : q * (c₁ * α₁ ^ n) / (2 * t) = q / t * (c₁ * α₁ ^ n) / 2 := by
      field_simp
    have h5 : q / t * |L| ≤ q / t * (c₂ * α₂ ^ n) := mul_le_mul_of_nonneg_left hhin hqt.le
    have h6 : κ₂ * q * α₂ ^ n = 3 / 2 * (q / t * (c₂ * α₂ ^ n)) := by
      rw [hκ₂]
      field_simp
    rw [h6]
    linarith [le_trans hE hEhalf]
  have hlt1 : κ₂ * q * α₂ ^ n < 1 := by
    have hnn : 0 ≤ κ₂ * q * α₂ ^ n := by positivity
    rw [← pow_lt_one_iff_of_nonneg hnn (Nat.succ_ne_zero s)]
    have hqpow : (q : ℝ) ^ (s + 1) ≤ ((q : ℝ) * H) ^ s := by
      have hq' : (q : ℝ) ≤ (H : ℝ) ^ s := by exact_mod_cast hqH
      rw [pow_succ, mul_pow]
      exact mul_le_mul_of_nonneg_left hq' (by positivity)
    have hXs : X ^ s ≤ ((β / α₁) ^ (n + 1)) ^ s :=
      pow_le_pow_left₀ (le_trans zero_le_one hX1) hn2.le s
    have hXs' : X ^ s = κ₁ ^ s * ((q : ℝ) * H) ^ s := by
      rw [hX, ← mul_pow]
      ring
    have hqH' : ((q : ℝ) * H) ^ s ≤ ((β / α₁) ^ (n + 1)) ^ s / κ₁ ^ s := by
      rw [le_div_iff₀ (pow_pos hκ₁0 s), mul_comm, ← hXs']
      exact hXs
    calc (κ₂ * q * α₂ ^ n) ^ (s + 1)
        = κ₂ ^ (s + 1) * (α₂ ^ n) ^ (s + 1) * (q : ℝ) ^ (s + 1) := by ring
      _ ≤ κ₂ ^ (s + 1) * (α₂ ^ n) ^ (s + 1) * (((β / α₁) ^ (n + 1)) ^ s / κ₁ ^ s) :=
          mul_le_mul_of_nonneg_left (le_trans hqpow hqH') (by positivity)
      _ = K * ρ ^ n := by
          rw [hK, hρ]
          field_simp
          ring
      _ < 1 := hsn
  have hzabs : |(z : ℝ)| < 1 := lt_of_le_of_lt hzup hlt1
  have hz0 : z = 0 := by
    have : |z| < 1 := by exact_mod_cast hzabs
    exact Int.abs_lt_one_iff.mp this
  rw [hz0] at hzlow
  simp at hzlow

/-- **Sandwich linear independence criterion.**  Integer linear forms `L_n` in the real numbers
`ξ_j` with heights at most `C β^n` and `c₁ α₁^n ≤ |L_n(ξ)| ≤ c₂ α₂^n` eventually, with
`0 < α₁ ≤ α₂ < 1 < β`, force `β / α₁ ≤ (β α₂ / α₁) ^ d` for the dimension `d` of the rational
span of the `ξ_j`.  No limit of `|L_n(ξ)|^(1/n)` is assumed. -/
theorem sandwich_rank {N : ℕ} (ξ : Fin N → ℝ) (l : ℕ → Fin N → ℤ)
    {α₁ α₂ β C c₁ c₂ : ℝ} (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ < 1) (hβ : 1 < β)
    (hC : 0 < C) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hl : ∀ᶠ n in atTop, ∀ j, |(l n j : ℝ)| ≤ C * β ^ n)
    (hlo : ∀ᶠ n in atTop, c₁ * α₁ ^ n ≤ |∑ j, (l n j : ℝ) * ξ j|)
    (hhi : ∀ᶠ n in atTop, |∑ j, (l n j : ℝ) * ξ j| ≤ c₂ * α₂ ^ n) :
    β / α₁ ≤ (β * α₂ / α₁) ^ Module.finrank ℚ (Submodule.span ℚ (Set.range ξ)) := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℚ ℝ, V = Submodule.span ℚ (Set.range ξ) := ⟨_, rfl⟩
  rw [← hV]
  have hfin : FiniteDimensional ℚ V := by
    rw [hV]
    exact FiniteDimensional.span_of_finite ℚ (Set.finite_range ξ)
  have hmem : ∀ j, ξ j ∈ V := fun j => by
    rw [hV]
    exact Submodule.subset_span ⟨j, rfl⟩
  rcases Nat.eq_zero_or_pos (Module.finrank ℚ V) with h0 | hpos
  · exfalso
    have hz : ∀ j, ξ j = 0 := fun j => by
      have h := (_root_.finrank_zero_iff_forall_zero.mp h0) ⟨ξ j, hmem j⟩
      exact congrArg Subtype.val h
    obtain ⟨n, hn⟩ := hlo.exists
    simp only [hz, mul_zero, Finset.sum_const_zero, abs_zero] at hn
    have : 0 < c₁ * α₁ ^ n := by positivity
    linarith
  · obtain ⟨s, hs⟩ : ∃ s, Module.finrank ℚ V = s + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hs]
    obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (s + 1)) ℚ V) :=
      ⟨Module.finBasisOfFinrankEq ℚ V hs⟩
    obtain ⟨θ, hθ⟩ : ∃ θ : Fin (s + 1) → ℝ, θ = fun i => (b i : ℝ) := ⟨_, rfl⟩
    have hθ0 : θ 0 ≠ 0 := by
      rw [hθ]
      exact fun h => b.ne_zero 0 (Subtype.ext h)
    obtain ⟨r, hr⟩ : ∃ r : Fin N → Fin (s + 1) → ℚ, r = fun j i => b.repr ⟨ξ j, hmem j⟩ i :=
      ⟨_, rfl⟩
    have hξ : ∀ j, ξ j = ∑ i, (r j i : ℝ) * θ i := fun j => by
      have h := congrArg (fun v : V => (v : ℝ)) (b.sum_repr ⟨ξ j, hmem j⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def] at h
      rw [hr, hθ]
      exact h.symm
    -- common denominator
    obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℕ, Δ = ∏ j, ∏ i, (r j i).den := ⟨_, rfl⟩
    have hΔ0 : (0 : ℝ) < Δ := by
      have : 0 < Δ := by
        rw [hΔ]
        exact Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => (r j i).den_pos
      exact_mod_cast this
    have hint : ∀ j i, ∃ a : ℤ, (a : ℝ) = Δ * (r j i : ℝ) := fun j i => by
      obtain ⟨k, hk⟩ : (r j i).den ∣ Δ := by
        rw [hΔ]
        exact (Finset.dvd_prod_of_mem (fun i => (r j i).den) (Finset.mem_univ i)).trans
          (Finset.dvd_prod_of_mem (fun j => ∏ i, (r j i).den) (Finset.mem_univ j))
      have hd : ((r j i).den : ℝ) ≠ 0 := by exact_mod_cast (r j i).den_nz
      refine ⟨(r j i).num * k, ?_⟩
      rw [hk, Rat.cast_def]
      push_cast
      field_simp
    choose A hA using hint
    obtain ⟨l', hl'⟩ : ∃ l' : ℕ → Fin (s + 1) → ℤ, l' = fun n i => ∑ j, l n j * A j i := ⟨_, rfl⟩
    have hval : ∀ n, ∑ i, (l' n i : ℝ) * θ i = Δ * ∑ j, (l n j : ℝ) * ξ j := fun n => by
      rw [hl']
      push_cast
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hξ j, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hA j i]
      ring
    obtain ⟨Am, hAm⟩ : ∃ Am : ℝ, Am = ∑ j, ∑ i, |(A j i : ℝ)| + 1 := ⟨_, rfl⟩
    have hAm0 : 0 < Am := by
      rw [hAm]
      positivity
    have hAle : ∀ j i, |(A j i : ℝ)| ≤ Am := fun j i => by
      rw [hAm]
      have h1 : |(A j i : ℝ)| ≤ ∑ i, |(A j i : ℝ)| :=
        Finset.single_le_sum (f := fun i => |(A j i : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
      have h2 : ∑ i, |(A j i : ℝ)| ≤ ∑ j, ∑ i, |(A j i : ℝ)| :=
        Finset.single_le_sum (f := fun j => ∑ i, |(A j i : ℝ)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      linarith
    have hl2 : ∀ᶠ n in atTop, ∀ i, |(l' n i : ℝ)| ≤ ((N + 1) * Am * C) * β ^ n := by
      filter_upwards [hl] with n hn i
      rw [hl']
      push_cast
      calc |∑ j, (l n j : ℝ) * (A j i : ℝ)|
          ≤ ∑ j, |(l n j : ℝ) * (A j i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (C * β ^ n) * Am := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hn j) (hAle j i) (abs_nonneg _) (by positivity)
        _ = N * ((C * β ^ n) * Am) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((N + 1) * Am * C) * β ^ n := by
            have : 0 ≤ (C * β ^ n) * Am := by positivity
            nlinarith
    have hlo2 : ∀ᶠ n in atTop, (Δ * c₁) * α₁ ^ n ≤ |∑ i, (l' n i : ℝ) * θ i| := by
      filter_upwards [hlo] with n hn
      rw [hval n, abs_mul, abs_of_pos hΔ0, mul_assoc]
      exact mul_le_mul_of_nonneg_left hn hΔ0.le
    have hhi2 : ∀ᶠ n in atTop, |∑ i, (l' n i : ℝ) * θ i| ≤ (Δ * c₂) * α₂ ^ n := by
      filter_upwards [hhi] with n hn
      rw [hval n, abs_mul, abs_of_pos hΔ0, mul_assoc]
      exact mul_le_mul_of_nonneg_left hn hΔ0.le
    have hcore := sandwich_core θ hθ0 l' hα₁ hα₁₂ hα₂ hβ (by positivity : 0 < (N + 1) * Am * C)
      (mul_pos hΔ0 hc₁) (mul_pos hΔ0 hc₂) hl2 hlo2 hhi2
    have hy0 : 0 < β / α₁ := div_pos (lt_trans one_pos hβ) hα₁
    have hsplit : (β * α₂ / α₁) ^ (s + 1) = β / α₁ * ((β / α₁) ^ s * α₂ ^ (s + 1)) := by
      rw [show β * α₂ / α₁ = β / α₁ * α₂ by ring, mul_pow, pow_succ (β / α₁)]
      ring
    rw [hsplit]
    exact le_mul_of_one_le_right hy0.le hcore

/-- O3 control: the lower bound `c₁ α₁^n ≤ |L_n(ξ)|` cannot be dropped.  The zero forms on
`ξ = (1)` satisfy the height bound and the upper bound, and the conclusion of
`sandwich_rank` fails. -/
theorem o3_sandwich_lower_bound_needed :
    ∃ (ξ : Fin 1 → ℝ) (l : ℕ → Fin 1 → ℤ) (α₁ α₂ β C c₁ c₂ : ℝ),
      0 < α₁ ∧ α₁ ≤ α₂ ∧ α₂ < 1 ∧ 1 < β ∧ 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ᶠ n in atTop, ∀ j, |(l n j : ℝ)| ≤ C * β ^ n) ∧
      (∀ᶠ n in atTop, |∑ j, (l n j : ℝ) * ξ j| ≤ c₂ * α₂ ^ n) ∧
      ¬ (β / α₁ ≤ (β * α₂ / α₁) ^ Module.finrank ℚ (Submodule.span ℚ (Set.range ξ))) := by
  refine ⟨fun _ => 1, fun _ _ => 0, 1 / 2, 1 / 2, 2, 1, 1, 1, by norm_num, le_refl _,
    by norm_num, by norm_num, one_pos, one_pos, one_pos, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun n j => by
      simp only [Int.cast_zero, abs_zero]
      positivity
  · exact Eventually.of_forall fun n => by
      simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, abs_zero]
      positivity
  · have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range fun _ : Fin 1 => (1 : ℝ))) = 1 := by
      rw [Set.range_const]
      exact finrank_span_singleton one_ne_zero
    rw [h1]
    norm_num

/-- The real zeta value `ζ(i) = ∑_{k ≥ 0} 1 / (k + 1)^i` as a real series. -/
noncomputable def zetaR (i : ℕ) : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ i)

/-- Bridge to Mathlib's complex `riemannZeta` at natural arguments `i ≥ 2`. -/
theorem riemannZeta_natCast_eq_zetaR {i : ℕ} (hi : 2 ≤ i) :
    riemannZeta (i : ℂ) = ((zetaR i : ℝ) : ℂ) := by
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ i) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ i = 0 := by
    rw [Nat.cast_zero, zero_pow (by omega), div_zero]
  have hshift : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ i = zetaR i := by
    rw [hs.tsum_eq_zero_add, h0, zero_add, zetaR]
    refine tsum_congr fun k => ?_
    push_cast
    rfl
  rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < i), ← hshift, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  push_cast
  rfl

/-- The rank-growth statement of Ball and Rivoal in real series form: the dimension over `ℚ` of
the span of `1, ζ(3), ζ(5), …, ζ(2s + 1)` is unbounded in `s`.  It is the only input of the
wrappers below; this module does not prove it. -/
def RankGrowth : Prop :=
  ∀ M : ℕ, ∃ s : ℕ, M ≤ Module.finrank ℚ
    (Submodule.span ℚ (insert (1 : ℝ) (Set.range fun j : Fin s => zetaR (2 * j.1 + 3))))

/-- Unbounded rank of `1, x_0, x_1, …` over `ℚ` forces infinitely many irrational `x_j`. -/
theorem infinite_irrational_of_rank_unbounded (x : ℕ → ℝ)
    (h : ∀ M : ℕ, ∃ s : ℕ, M ≤ Module.finrank ℚ
      (Submodule.span ℚ (insert (1 : ℝ) (Set.range fun j : Fin s => x j.1)))) :
    {j : ℕ | Irrational (x j)}.Infinite := by
  classical
  intro hfin
  obtain ⟨s, hs⟩ := h (hfin.toFinset.card + 2)
  obtain ⟨B, hB⟩ : ∃ B : Finset ℝ, B = insert (1 : ℝ) (hfin.toFinset.image x) := ⟨_, rfl⟩
  have hle : Submodule.span ℚ (insert (1 : ℝ) (Set.range fun j : Fin s => x j.1))
      ≤ Submodule.span ℚ (B : Set ℝ) := by
    rw [Submodule.span_le]
    rintro y (rfl | ⟨j, rfl⟩)
    · exact Submodule.subset_span (by rw [hB]; simp)
    · by_cases hj : Irrational (x j.1)
      · refine Submodule.subset_span ?_
        rw [hB]
        simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
          Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact Or.inr ⟨j.1, hj, rfl⟩
      · rw [Irrational, not_not] at hj
        obtain ⟨q, hq⟩ := hj
        have h1 : (1 : ℝ) ∈ Submodule.span ℚ (B : Set ℝ) :=
          Submodule.subset_span (by rw [hB]; simp)
        have h2 := Submodule.smul_mem _ q h1
        rw [Rat.smul_def, mul_one] at h2
        change x j.1 ∈ _
        rw [← hq]
        exact h2
  have hfd : FiniteDimensional ℚ (Submodule.span ℚ (B : Set ℝ)) :=
    FiniteDimensional.span_finset ℚ B
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank ℚ (Submodule.span ℚ (B : Set ℝ)) ≤ B.card :=
    finrank_span_finset_le_card B
  have h3 : B.card ≤ hfin.toFinset.card + 1 := by
    rw [hB]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)
  omega

/-- Real series form: rank growth gives infinitely many `n` with `∑ 1 / (k + 1)^(2n + 1)`
irrational. -/
theorem infinite_irrational_zetaR_odd (h : RankGrowth) :
    {n : ℕ | Irrational (∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * n + 1)))}.Infinite := by
  have h1 := infinite_irrational_of_rank_unbounded (fun j => zetaR (2 * j + 3)) h
  refine (h1.image (f := fun j => j + 1) (fun a _ b _ hab => by simpa using hab)).mono ?_
  rintro n ⟨j, hj, rfl⟩
  have : 2 * (j + 1) + 1 = 2 * j + 3 := by ring
  simp only [Set.mem_ofPred_eq] at hj ⊢
  rw [this]
  exact hj

/-- The statement `infinite_irrational_at_odd` of `google-deepmind/formal-conjectures`
(`FormalConjectures/Wikipedia/RiemannZetaValues.lean`), from rank growth.  The value at `n = 0`
is Mathlib's convention for `riemannZeta 1` and plays no role. -/
theorem infinite_irrational_at_odd_of_rankGrowth (h : RankGrowth) :
    { n : ℕ | ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite := by
  have h1 := infinite_irrational_of_rank_unbounded (fun j => zetaR (2 * j + 3)) h
  refine (h1.image (f := fun j => j + 1) (fun a _ b _ hab => by simpa using hab)).mono ?_
  rintro n ⟨j, hj, rfl⟩
  refine ⟨zetaR (2 * j + 3), hj, ?_⟩
  have h2 := riemannZeta_natCast_eq_zetaR (i := 2 * j + 3) (by omega)
  rw [← h2]
  congr 1
  push_cast
  ring

/-- Rank growth in terms of Mathlib's `riemannZeta`: the dimension over `ℚ` of the span of
`1, ζ(3), ζ(5), …, ζ(2s + 1)` is unbounded, from rank growth of the real series. -/
theorem finrank_riemannZeta_odd_unbounded (h : RankGrowth) :
    ∀ M : ℕ, ∃ s : ℕ, M ≤ Module.finrank ℚ (Submodule.span ℚ
      (insert (1 : ℝ) ((fun j : Fin s => (riemannZeta (2 * j.1 + 3)).re) '' Set.univ))) := by
  intro M
  obtain ⟨s, hs⟩ := h M
  refine ⟨s, ?_⟩
  have : (fun j : Fin s => (riemannZeta (2 * j.1 + 3)).re) =
      fun j : Fin s => zetaR (2 * j.1 + 3) := by
    funext j
    have h2 := riemannZeta_natCast_eq_zetaR (i := 2 * j.1 + 3) (by omega)
    have h3 : ((2 * j.1 + 3 : ℕ) : ℂ) = 2 * (j.1 : ℂ) + 3 := by push_cast; ring
    rw [← h3, h2, Complex.ofReal_re]
  rw [this, Set.image_univ]
  exact hs

/-- Conformance check: the statement text of `google-deepmind/formal-conjectures`
(`FormalConjectures/Wikipedia/RiemannZetaValues.lean`, fetched 2026-12-02, written there with
`∃ x,` and no type ascription) is proved by the same term. -/
example (h : RankGrowth) :
    { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite :=
  infinite_irrational_at_odd_of_rankGrowth h

end PiTower.Staging.W30B0NesterenkoSandwichAndWrappers
