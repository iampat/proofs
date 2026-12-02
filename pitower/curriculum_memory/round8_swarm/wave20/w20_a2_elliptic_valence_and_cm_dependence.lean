import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Countable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8SchneiderLatticePeriods
import PiTower.Verified.Round8WeierstrassDifferentialRing

/-
# Elliptic Valence, Discriminant, Homothety, Algebraic Witnesses, Non-Vacuity, and CM Dependence

Formalizes Slot W20-A2:
1. Exact valence of `PeriodPair.weierstrassP`, nonvanishing of the lattice discriminant
   `g₂ ^ 3 - 27 * g₃ ^ 2`, and the exact zero set of `PeriodPair.derivWeierstrassP`.
2. Lattice homothety `L' = c * L` for `c ≠ 0` and scaling laws for `g₂, g₃, ℘`.
3. Algebraic-invariant lattice witnesses (`g₃ = 0` or `g₂ = 0`) and non-vacuity of
   Schneider's 1937 period transcendence theorem.
4. Algebraic dependence of `(℘(z), ℘(β * z))` over `ℂ` forces complex multiplication,
   and `tauEval L P z = 0` forces `L.ω₂ / L.ω₁` to satisfy a nontrivial quadratic over `ℤ`.
5. O3 controls for the square lattice `i`-symmetry and off-lattice discriminant vanishing.
-/

namespace PiTower.Staging.W20A2EllipticValenceAndCmDependence

open Complex Filter Topology
open PiTower.Round8WeierstrassDifferentialRing
open PiTower.Round8SchneiderEllipticFoundation (omega1_ne_zero)
open PiTower.Round8SchneiderLatticePeriods
  (squarePeriodPair squarePeriodPair_g3_eq_zero squarePeriodPair_g2_ne_zero
   hexagonalPeriodPair hexagonalPeriodPair_g2_eq_zero hexagonalPeriodPair_g3_ne_zero
   schneider_all_nonzero_lattice_periods_transcendental)

noncomputable def tauEval (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ) (w : ℂ) : ℂ := MvPolynomial.eval (fun i : Fin 2 => if i = 0 then PeriodPair.weierstrassP L w else PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w)) P

section ValenceDiscriminantZeros

private lemma countable_lattice (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (countable_of_Lindelof_of_discrete (X := L.lattice))

/-- Polynomials in `X 1, X 2, X 3` only (no explicit `z`). -/
private inductive NoX0 : MvPolynomial (Fin 4) ℤ → Prop
  | const (c : ℤ) : NoX0 (MvPolynomial.C c)
  | var1 : NoX0 (MvPolynomial.X 1)
  | var2 : NoX0 (MvPolynomial.X 2)
  | var3 : NoX0 (MvPolynomial.X 3)
  | add {P Q} : NoX0 P → NoX0 Q → NoX0 (P + Q)
  | mul {P Q} : NoX0 P → NoX0 Q → NoX0 (P * Q)

private lemma noX0_zero : NoX0 0 := by simpa using NoX0.const 0

private lemma noX0_weierDZ {Q : MvPolynomial (Fin 4) ℤ} (h : NoX0 Q) : NoX0 (weierDZ Q) := by
  induction h with
  | const c => rw [weierDZ_C]; exact noX0_zero
  | var1 => rw [weierDZ_X1]; exact NoX0.var2
  | var2 =>
    rw [weierDZ_X2]
    have h6 : NoX0 (6 * MvPolynomial.X 1 ^ 2) := by
      have : (6 : MvPolynomial (Fin 4) ℤ) = MvPolynomial.C 6 := by simp
      rw [this, pow_two]
      exact NoX0.mul (NoX0.const 6) (NoX0.mul NoX0.var1 NoX0.var1)
    have hneg : NoX0 (MvPolynomial.C (-1) * MvPolynomial.X 3) :=
      NoX0.mul (NoX0.const (-1)) NoX0.var3
    have heq : (6 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 3 : MvPolynomial (Fin 4) ℤ) =
        6 * MvPolynomial.X 1 ^ 2 + MvPolynomial.C (-1) * MvPolynomial.X 3 := by
      simp [sub_eq_add_neg]
    rw [heq]
    exact NoX0.add h6 hneg
  | var3 => rw [weierDZ_X3]; exact noX0_zero
  | add _ _ ihP ihQ => rw [weierDZ_add]; exact NoX0.add ihP ihQ
  | mul hP hQ ihP ihQ =>
    rw [weierDZ_mul]
    exact NoX0.add (NoX0.mul ihP hQ) (NoX0.mul hP ihQ)

private lemma noX0_iterate (t : ℕ) : NoX0 (weierDZ^[t] (MvPolynomial.X 1)) := by
  induction t with
  | zero => exact NoX0.var1
  | succ t ih => rw [Function.iterate_succ_apply']; exact noX0_weierDZ ih

private lemma noX0_aeval_congr {Q : MvPolynomial (Fin 4) ℤ} (h : NoX0 Q) {f g : Fin 4 → ℂ}
    (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) :
    MvPolynomial.aeval f Q = MvPolynomial.aeval g Q := by
  induction h with
  | const c => simp
  | var1 => simpa using h1
  | var2 => simpa using h2
  | var3 => simpa using h3
  | add _ _ ihP ihQ => rw [map_add, map_add, ihP, ihQ]
  | mul _ _ ihP ihQ => rw [map_mul, map_mul, ihP, ihQ]

/-- All derivatives of `℘` at `u` and `w` agree when `℘` and `℘'` agree there. -/
private lemma iteratedDeriv_weierstrassP_eq (L : PeriodPair) {u w : ℂ} (hu : u ∉ L.lattice)
    (hw : w ∉ L.lattice) (h1 : PeriodPair.weierstrassP L u = PeriodPair.weierstrassP L w)
    (h2 : PeriodPair.derivWeierstrassP L u = PeriodPair.derivWeierstrassP L w) (t : ℕ) :
    iteratedDeriv t (PeriodPair.weierstrassP L) u =
      iteratedDeriv t (PeriodPair.weierstrassP L) w := by
  have hev : PeriodPair.weierstrassP L =
      fun z => MvPolynomial.aeval (weierPt L z) (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) := by
    ext z
    simp [weierPt]
  rw [hev, iteratedDeriv_aeval_weierPt L (MvPolynomial.X 1) t u hu,
    iteratedDeriv_aeval_weierPt L (MvPolynomial.X 1) t w hw]
  refine noX0_aeval_congr (noX0_iterate t) ?_ ?_ ?_
  · simpa [weierPt] using h1
  · simpa [weierPt] using h2
  · simp [weierPt]

/-- If `℘` and `℘'` agree at `u` and `w`, both off the lattice, then `u - w` is a period. -/
lemma sub_mem_lattice_of_weierstrassP_eq_of_deriv_eq (L : PeriodPair) {u w : ℂ}
    (hu : u ∉ L.lattice) (hw : w ∉ L.lattice)
    (h1 : PeriodPair.weierstrassP L u = PeriodPair.weierstrassP L w)
    (h2 : PeriodPair.derivWeierstrassP L u = PeriodPair.derivWeierstrassP L w) :
    u - w ∈ L.lattice := by
  by_contra hp
  let F : ℂ → ℂ := (fun z => PeriodPair.weierstrassP L (z + (u - w))) - PeriodPair.weierstrassP L
  let U : Set ℂ := ((L.lattice : Set ℂ) ∪ (fun l => l - (u - w)) '' (L.lattice : Set ℂ))ᶜ
  have hcount : ((L.lattice : Set ℂ) ∪ (fun l => l - (u - w)) '' (L.lattice : Set ℂ)).Countable := by
    have hc : (L.lattice : Set ℂ).Countable := countable_lattice L
    exact hc.union (hc.image _)
  have hUpre : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ)
      hcount).isPreconnected
  have hmemU : ∀ z, z ∈ U ↔ z ∉ L.lattice ∧ z + (u - w) ∉ L.lattice := by
    intro z
    simp only [U, Set.mem_compl_iff, Set.mem_union, Set.mem_image, SetLike.mem_coe, not_or]
    constructor
    · rintro ⟨hz1, hz2⟩
      exact ⟨hz1, fun h => hz2 ⟨z + (u - w), h, by ring⟩⟩
    · rintro ⟨hz1, hz2⟩
      refine ⟨hz1, ?_⟩
      rintro ⟨l, hl, rfl⟩
      exact hz2 (by simpa using hl)
  have hshift : ∀ z, z + (u - w) ∉ L.lattice →
      AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L (z + (u - w))) z := by
    intro z hz2
    have h := L.analyticOnNhd_weierstrassP (z + (u - w)) hz2
    exact h.comp_of_eq (analyticAt_id.add analyticAt_const) rfl
  have hFan : AnalyticOnNhd ℂ F U := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := (hmemU z).mp hz
    exact (hshift z hz2).sub (L.analyticOnNhd_weierstrassP z hz1)
  have hwu : w + (u - w) = u := by ring
  have hwU : w ∈ U := (hmemU w).mpr ⟨hw, by rw [hwu]; exact hu⟩
  have hder : ∀ t, iteratedDeriv t F w = 0 := by
    intro t
    have hA : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L (z + (u - w))) w :=
      hshift w (by rw [hwu]; exact hu)
    have hB : AnalyticAt ℂ (PeriodPair.weierstrassP L) w := L.analyticOnNhd_weierstrassP w hw
    change iteratedDeriv t ((fun z => PeriodPair.weierstrassP L (z + (u - w))) -
      PeriodPair.weierstrassP L) w = 0
    rw [iteratedDeriv_sub hA.contDiffAt hB.contDiffAt, iteratedDeriv_comp_add_const]
    beta_reduce
    rw [hwu, iteratedDeriv_weierstrassP_eq L hu hw h1 h2 t, sub_self]
  have hloc : ∀ᶠ z in 𝓝 w, F z = 0 :=
    eventually_eq_zero_of_iteratedDeriv_eq_zero F w (hFan w hwU) hder
  have hzero : Set.EqOn F 0 U :=
    hFan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUpre hwU hloc
  have hnear1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice := by
    have h0 := L.compl_lattice_sdiff_singleton_mem_nhds 0
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with z hz hz0 hmem
    exact hz ⟨hmem, hz0⟩
  have hnear2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z + (u - w) ∉ L.lattice := by
    have hopen : IsOpen {z : ℂ | z + (u - w) ∉ L.lattice} :=
      L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
    have h0 : (0 : ℂ) ∈ {z : ℂ | z + (u - w) ∉ L.lattice} := by simpa using hp
    exact nhdsWithin_le_nhds (hopen.mem_nhds h0)
  have hEq : (fun z => PeriodPair.weierstrassP L (z + (u - w))) =ᶠ[𝓝[≠] (0 : ℂ)]
      PeriodPair.weierstrassP L := by
    filter_upwards [hnear1, hnear2] with z hz1 hz2
    have hz := hzero ((hmemU z).mpr ⟨hz1, hz2⟩)
    simpa [F, sub_eq_zero] using hz
  have hord := meromorphicOrderAt_congr hEq
  rw [L.order_weierstrassP 0 (zero_mem _)] at hord
  have hnn : 0 ≤ meromorphicOrderAt (fun z => PeriodPair.weierstrassP L (z + (u - w))) 0 :=
    (hshift 0 (by simpa using hp)).meromorphicOrderAt_nonneg
  rw [hord] at hnn
  exact absurd hnn (by decide)

/-- Exact valence of `℘`: off the lattice, `℘ u = ℘ w` iff `u ≡ ± w` modulo the lattice. -/
theorem weierstrassP_eq_iff (L : PeriodPair) (u w : ℂ) (hu : u ∉ L.lattice) (hw : w ∉ L.lattice) :
    PeriodPair.weierstrassP L u = PeriodPair.weierstrassP L w ↔
      u - w ∈ L.lattice ∨ u + w ∈ L.lattice := by
  constructor
  · intro h1
    have hsq : PeriodPair.derivWeierstrassP L u ^ 2 = PeriodPair.derivWeierstrassP L w ^ 2 := by
      rw [L.derivWeierstrassP_sq u hu, L.derivWeierstrassP_sq w hw, h1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h2 | h2
    · exact Or.inl (sub_mem_lattice_of_weierstrassP_eq_of_deriv_eq L hu hw h1 h2)
    · right
      have hnu : -u ∉ L.lattice := fun h => hu (by simpa using neg_mem h)
      have h1' : PeriodPair.weierstrassP L (-u) = PeriodPair.weierstrassP L w := by
        rw [L.weierstrassP_neg, h1]
      have h2' : PeriodPair.derivWeierstrassP L (-u) = PeriodPair.derivWeierstrassP L w := by
        rw [L.derivWeierstrassP_neg, h2, neg_neg]
      have h := sub_mem_lattice_of_weierstrassP_eq_of_deriv_eq L hnu hw h1' h2'
      have h' := neg_mem h
      have he : -(-u - w) = u + w := by ring
      rwa [he] at h'
  · rintro (h | h)
    · have := L.weierstrassP_add_coe w ⟨u - w, h⟩
      have he : w + (u - w) = u := by ring
      simpa [he] using this
    · have := L.weierstrassP_add_coe (-w) ⟨u + w, h⟩
      have he : -w + (u + w) = u := by ring
      simpa [he] using this

private lemma derivWeierstrassP_half (L : PeriodPair) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.derivWeierstrassP L (l / 2) = 0 := by
  have hper := L.derivWeierstrassP_add_coe (-(l / 2)) ⟨l, hl⟩
  have hadd : -(l / 2) + l = l / 2 := by ring
  rw [hadd, L.derivWeierstrassP_neg] at hper
  exact CharZero.eq_neg_self_iff.mp hper

private lemma half_cubic (L : PeriodPair) {l : ℂ} (hl : l ∈ L.lattice) (hl2 : l / 2 ∉ L.lattice) :
    4 * PeriodPair.weierstrassP L (l / 2) ^ 3 - L.g₂ * PeriodPair.weierstrassP L (l / 2) - L.g₃ = 0 := by
  have hsq := L.derivWeierstrassP_sq (l / 2) hl2
  rw [derivWeierstrassP_half L hl, zero_pow (by decide : 2 ≠ 0)] at hsq
  exact hsq.symm

private lemma half_sum_notMem (L : PeriodPair) : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := by
  have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by simp)
  have he : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ = (L.ω₁ + L.ω₂) / 2 := by
    push_cast; ring
  rwa [he] at h

private lemma half_diff_notMem (L : PeriodPair) : (L.ω₁ - L.ω₂) / 2 ∉ L.lattice := by
  have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -(1 / 2))).not.mpr (by simp)
  have he : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((-(1 / 2) : ℚ) : ℂ) * L.ω₂ = (L.ω₁ - L.ω₂) / 2 := by
    push_cast; ring
  rwa [he] at h

/-- The three half-period values of `℘` are pairwise distinct. -/
theorem half_period_values_distinct (L : PeriodPair) :
    PeriodPair.weierstrassP L (L.ω₁ / 2) ≠ PeriodPair.weierstrassP L (L.ω₂ / 2) ∧
    PeriodPair.weierstrassP L (L.ω₁ / 2) ≠ PeriodPair.weierstrassP L ((L.ω₁ + L.ω₂) / 2) ∧
    PeriodPair.weierstrassP L (L.ω₂ / 2) ≠ PeriodPair.weierstrassP L ((L.ω₁ + L.ω₂) / 2) := by
  have h1 := L.ω₁_div_two_notMem_lattice
  have h2 := L.ω₂_div_two_notMem_lattice
  have h3 := half_sum_notMem L
  have h4 := half_diff_notMem L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases (weierstrassP_eq_iff L _ _ h1 h2).mp h with h | h
    · exact h4 (by convert h using 1; ring)
    · exact h3 (by convert h using 1; ring)
  · rcases (weierstrassP_eq_iff L _ _ h1 h3).mp h with h | h
    · apply h2
      have := neg_mem h
      convert this using 1; ring
    · apply h2
      have := sub_mem h L.ω₁_mem_lattice
      convert this using 1; ring
  · rcases (weierstrassP_eq_iff L _ _ h2 h3).mp h with h | h
    · apply h1
      have := neg_mem h
      convert this using 1; ring
    · apply h1
      have := sub_mem h L.ω₂_mem_lattice
      convert this using 1; ring

private lemma disc_ne_zero_of_three_roots {g₂ g₃ e₁ e₂ e₃ : ℂ}
    (h1 : 4 * e₁ ^ 3 - g₂ * e₁ - g₃ = 0) (h2 : 4 * e₂ ^ 3 - g₂ * e₂ - g₃ = 0)
    (h3 : 4 * e₃ ^ 3 - g₂ * e₃ - g₃ = 0) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    g₂ ^ 3 - 27 * g₃ ^ 2 = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 ∧
      g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 := by
  have ha : g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by
    have : (e₁ - e₂) * (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h12
    · linear_combination -h
  have hb : g₂ = 4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) := by
    have : (e₁ - e₃) * (4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂) = 0 := by linear_combination h1 - h3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h13
    · linear_combination -h
  have hs : e₁ + e₂ + e₃ = 0 := by
    have : (e₂ - e₃) * (e₁ + e₂ + e₃) = 0 := by linear_combination (hb - ha) / 4
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h23
    · exact h
  have he3 : e₃ = -e₁ - e₂ := by linear_combination hs
  have hg3 : g₃ = 4 * e₁ ^ 3 - g₂ * e₁ := by linear_combination -h1
  have hid : g₂ ^ 3 - 27 * g₃ ^ 2 = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
    rw [hg3, ha, he3]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hne : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h23)
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hne)

/-- The discriminant of a period lattice does not vanish. -/
theorem discriminant_ne_zero (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  obtain ⟨h12, h13, h23⟩ := half_period_values_distinct L
  have hs : L.ω₁ + L.ω₂ ∈ L.lattice := add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  exact (disc_ne_zero_of_three_roots (half_cubic L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice)
    (half_cubic L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice)
    (half_cubic L hs (half_sum_notMem L)) h12 h13 h23).2

/-- Off the lattice, `℘'` vanishes exactly at the half-lattice points. -/
theorem derivWeierstrassP_eq_zero_iff (L : PeriodPair) (w : ℂ) (hw : w ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L w = 0 ↔ (2 : ℂ) * w ∈ L.lattice := by
  have hneg : -w ∉ L.lattice := fun h => hw (by simpa using L.lattice.neg_mem h)
  constructor
  · intro h0
    have h1 : PeriodPair.weierstrassP L w = PeriodPair.weierstrassP L (-w) :=
      (L.weierstrassP_neg w).symm
    have h2 : PeriodPair.derivWeierstrassP L w = PeriodPair.derivWeierstrassP L (-w) := by
      rw [L.derivWeierstrassP_neg, h0, neg_zero]
    have h := sub_mem_lattice_of_weierstrassP_eq_of_deriv_eq L hw hneg h1 h2
    have he : w - -w = (2 : ℂ) * w := by ring
    rwa [he] at h
  · intro h
    have h' := derivWeierstrassP_half L h
    have he : (2 : ℂ) * w / 2 = w := by ring
    rwa [he] at h'

end ValenceDiscriminantZeros

section LatticeHomothety

private noncomputable def periodPairHomothety (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) : PeriodPair where
  ω₁ := c * L.ω₁
  ω₂ := c * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hmul : c * (s • L.ω₁ + t • L.ω₂) = 0 := by
      rw [← hst]
      simp only [Complex.real_smul]
      ring
    have hcomb : s • L.ω₁ + t • L.ω₂ = 0 := (mul_eq_zero.mp hmul).resolve_left hc
    exact LinearIndependent.pair_iff.mp L.indep s t hcomb

private noncomputable def periodPairHomothetyEquiv (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) :
    L.lattice ≃ (periodPairHomothety L c hc).lattice where
  toFun l := ⟨c * (l : ℂ), by
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp l.2
    refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
    dsimp [periodPairHomothety]
    rw [← hmn]
    ring⟩
  invFun l' := ⟨c⁻¹ * (l' : ℂ), by
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp l'.2
    refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
    dsimp [periodPairHomothety] at hmn
    rw [← hmn]
    field_simp⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc (l : ℂ))
  right_inv l' := Subtype.ext (mul_inv_cancel_left₀ hc (l' : ℂ))

private lemma periodPairHomothety_G (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (k : ℕ) :
    (periodPairHomothety L c hc).G k = L.G k / c ^ k := by
  let e := periodPairHomothetyEquiv L c hc
  change ∑' l' : (periodPairHomothety L c hc).lattice, ((l' : ℂ) ^ k)⁻¹ =
    (∑' l : L.lattice, ((l : ℂ) ^ k)⁻¹) / c ^ k
  rw [← e.tsum_eq, div_eq_inv_mul, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  change ((c * (l : ℂ)) ^ k)⁻¹ = (c ^ k)⁻¹ * ((l : ℂ) ^ k)⁻¹
  rw [mul_pow, mul_inv]

private lemma periodPairHomothety_weierstrassP (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    PeriodPair.weierstrassP (periodPairHomothety L c hc) (c * z) =
      PeriodPair.weierstrassP L z / c ^ 2 := by
  let e := periodPairHomothetyEquiv L c hc
  change ∑' l' : (periodPairHomothety L c hc).lattice,
      (1 / (c * z - (l' : ℂ)) ^ 2 - 1 / (l' : ℂ) ^ 2) =
    (∑' l : L.lattice, (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)) / c ^ 2
  rw [← e.tsum_eq, div_eq_inv_mul, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have hterm : ∀ x : ℂ, 1 / (c * x) ^ 2 = (c ^ 2)⁻¹ * (1 / x ^ 2) := fun x => by
    simp only [one_div, mul_pow, mul_inv]
  change 1 / (c * z - c * (l : ℂ)) ^ 2 - 1 / (c * (l : ℂ)) ^ 2 =
    (c ^ 2)⁻¹ * (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub c z (l : ℂ), hterm (z - (l : ℂ)), hterm (l : ℂ), ← mul_sub]

/-- Scaling a `PeriodPair` by a nonzero complex factor `c` scales `g₂` by `c ^ (-4)`,
`g₃` by `c ^ (-6)`, and `℘` by `c ^ (-2)`. -/
theorem exists_periodPair_homothety (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) :
    ∃ L' : PeriodPair, L'.ω₁ = c * L.ω₁ ∧ L'.ω₂ = c * L.ω₂ ∧
      L'.g₂ = L.g₂ / c ^ 4 ∧ L'.g₃ = L.g₃ / c ^ 6 ∧
      ∀ z : ℂ, PeriodPair.weierstrassP L' (c * z) = PeriodPair.weierstrassP L z / c ^ 2 := by
  refine ⟨periodPairHomothety L c hc, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [PeriodPair.g₂, periodPairHomothety_G L c hc 4]
    ring
  · simp only [PeriodPair.g₃, periodPairHomothety_G L c hc 6]
    ring
  · exact periodPairHomothety_weierstrassP L c hc

end LatticeHomothety

section AlgebraicWitnessesAndNonVacuity

/-- For any nonzero `a, b : ℂ`, there exist `PeriodPair` lattices realizing `(a, 0)` and
`(0, b)` as `(g₂, g₃)`. -/
theorem exists_periodPair_with_g2_or_g3_zero :
    (∀ a : ℂ, a ≠ 0 → ∃ L : PeriodPair, L.g₂ = a ∧ L.g₃ = 0) ∧
    (∀ b : ℂ, b ≠ 0 → ∃ L : PeriodPair, L.g₂ = 0 ∧ L.g₃ = b) := by
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hc4⟩ := IsAlgClosed.exists_pow_nat_eq (squarePeriodPair.g₂ / a) (by decide : 0 < 4)
    have hsg2 : squarePeriodPair.g₂ ≠ 0 := squarePeriodPair_g2_ne_zero
    have hdiv : squarePeriodPair.g₂ / a ≠ 0 := div_ne_zero hsg2 ha
    have hc : c ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 4 ≠ 0)] at hc4
      exact hdiv hc4.symm
    obtain ⟨L', _, _, hg₂, hg₃, _⟩ := exists_periodPair_homothety squarePeriodPair c hc
    refine ⟨L', ?_, ?_⟩
    · rw [hg₂, hc4]
      field_simp
    · rw [hg₃, squarePeriodPair_g3_eq_zero, zero_div]
  · obtain ⟨c, hc6⟩ := IsAlgClosed.exists_pow_nat_eq (hexagonalPeriodPair.g₃ / b) (by decide : 0 < 6)
    have hhg3 : hexagonalPeriodPair.g₃ ≠ 0 := hexagonalPeriodPair_g3_ne_zero
    have hdiv : hexagonalPeriodPair.g₃ / b ≠ 0 := div_ne_zero hhg3 hb
    have hc : c ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 6 ≠ 0)] at hc6
      exact hdiv hc6.symm
    obtain ⟨L', _, _, hg₂, hg₃, _⟩ := exists_periodPair_homothety hexagonalPeriodPair c hc
    refine ⟨L', ?_, ?_⟩
    · rw [hg₂, hexagonalPeriodPair_g2_eq_zero, zero_div]
    · rw [hg₃, hc6]
      field_simp

/-- Non-vacuity of Schneider's 1937 period theorem: there exists a `PeriodPair` whose
invariants `g₂, g₃` are algebraic over `ℚ` and every nonzero lattice period is
transcendental over `ℚ`. -/
theorem exists_periodPair_algebraic_invariants_transcendental_periods :
    ∃ L : PeriodPair, IsAlgebraic ℚ L.g₂ ∧ IsAlgebraic ℚ L.g₃ ∧
      ∀ l ∈ L.lattice, l ≠ 0 → Transcendental ℚ l := by
  obtain ⟨L, h2, h3⟩ := exists_periodPair_with_g2_or_g3_zero.1 4 (by norm_num)
  have hg2 : IsAlgebraic ℚ L.g₂ := by
    rw [h2, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num]
    exact isAlgebraic_natCast 4
  have hg3 : IsAlgebraic ℚ L.g₃ := by
    rw [h3]
    exact isAlgebraic_zero
  exact ⟨L, hg2, hg3, schneider_all_nonzero_lattice_periods_transcendental L hg2 hg3⟩

end AlgebraicWitnessesAndNonVacuity

section ComplexMultiplicationDependence

private lemma countable_weierstrassP_fiber (L : PeriodPair) (a : ℂ) :
    {z : ℂ | z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = a}.Countable := by
  by_cases hne : ({z : ℂ | z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = a}).Nonempty
  · obtain ⟨w₀, hw₀_not, hw₀_eq⟩ := hne
    have hsub : {z : ℂ | z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = a} ⊆
        ((fun x : ℂ => x + w₀) '' (L.lattice : Set ℂ)) ∪
          ((fun x : ℂ => x - w₀) '' (L.lattice : Set ℂ)) := by
      intro z hz
      rcases (weierstrassP_eq_iff L z w₀ hz.1 hw₀_not).mp (hz.2.trans hw₀_eq.symm) with
        h | h
      · exact Or.inl ⟨z - w₀, h, by ring⟩
      · exact Or.inr ⟨z + w₀, h, by ring⟩
    exact (((countable_lattice L).image _).union ((countable_lattice L).image _)).mono hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.countable_empty

/-- Any nontrivial algebraic relation between `℘(z)` and `℘(β * z)` forces `β` to map
`L.lattice` into itself up to a uniform positive integer multiplier `m`. -/
theorem cm_of_weierstrassP_alg_dep
    (L : PeriodPair) (β : ℂ) (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0)
    (hdep : ∀ z : ℂ, z ∉ L.lattice → β * z ∉ L.lattice →
      MvPolynomial.eval (fun i : Fin 2 =>
        if i = 0 then PeriodPair.weierstrassP L z else PeriodPair.weierstrassP L (β * z)) P = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ l ∈ L.lattice, (m : ℂ) * β * l ∈ L.lattice := by
  by_cases hβ : β = 0
  · subst hβ
    refine ⟨1, le_rfl, fun l _ => ?_⟩
    simp
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
  let P' : MvPolynomial (Fin 2) ℂ := MvPolynomial.renameEquiv ℂ σ P
  let Q : Polynomial (MvPolynomial (Fin 1) ℂ) := MvPolynomial.finSuccEquiv ℂ 1 P'
  have hP' : P' ≠ 0 := fun h => hP ((MvPolynomial.renameEquiv ℂ σ).injective (h.trans (map_zero _).symm))
  have hQ : Q ≠ 0 := fun h => hP' ((MvPolynomial.finSuccEquiv ℂ 1).injective (h.trans (map_zero _).symm))
  let N : ℕ := Q.natDegree
  have hevalQ : ∀ x y : ℂ,
      Polynomial.eval y (Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 => x)) Q) =
        MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) P := by
    intro x y
    rw [← MvPolynomial.eval_eq_eval_mv_eval' (fun _ : Fin 1 => x) y P']
    dsimp [P']
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
    refine congrArg (fun g => MvPolynomial.eval g P) (funext fun i => ?_)
    fin_cases i <;> simp [σ]
  let p_lead : Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (Q.coeff N)
  have hlc : Q.coeff N ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hp_lead : p_lead ≠ 0 := fun h =>
    hlc ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).injective (h.trans (map_zero _).symm))
  refine ⟨Nat.factorial N, Nat.succ_le_of_lt (Nat.factorial_pos N), fun l hl => ?_⟩
  let BadLead : Set ℂ :=
    {z : ℂ | z ∉ L.lattice ∧ Polynomial.eval (PeriodPair.weierstrassP L z) p_lead = 0}
  let S₁ : Set ℂ :=
    ⋃ k : Fin (N + 1), (fun z : ℂ => β * (z + ((k : ℕ) : ℂ) * l)) ⁻¹' (L.lattice : Set ℂ)
  let S₂ : Set ℂ :=
    ⋃ k : Fin (2 * N + 1), (fun z : ℂ => 2 * β * z + ((k : ℕ) : ℂ) * β * l) ⁻¹' (L.lattice : Set ℂ)
  have hBadLead : BadLead.Countable := by
    have hsub : BadLead ⊆ ⋃ a ∈ (p_lead.roots.toFinset : Set ℂ),
        {z : ℂ | z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = a} := by
      intro z hz
      simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨PeriodPair.weierstrassP L z, (Polynomial.mem_roots hp_lead).mpr hz.2, hz.1, rfl⟩
    exact ((p_lead.roots.toFinset.finite_toSet.countable).biUnion fun a _ =>
      countable_weierstrassP_fiber L a).mono hsub
  have hS₁ : S₁.Countable := by
    refine Set.countable_iUnion fun k => (countable_lattice L).preimage ?_
    intro z₁ z₂ h
    exact add_right_cancel (mul_left_cancel₀ hβ h)
  have hS₂ : S₂.Countable := by
    have h2β : (2 : ℂ) * β ≠ 0 := mul_ne_zero (by norm_num) hβ
    refine Set.countable_iUnion fun k => (countable_lattice L).preimage ?_
    intro z₁ z₂ h
    exact mul_left_cancel₀ h2β (add_right_cancel h)
  let Bad : Set ℂ := (L.lattice : Set ℂ) ∪ BadLead ∪ S₁ ∪ S₂
  have hBad : Bad.Countable :=
    (((countable_lattice L).union hBadLead).union hS₁).union hS₂
  have hz₀_exists : ∃ z₀ : ℂ, z₀ ∉ Bad := by
    by_contra h
    apply not_countable_complex
    refine hBad.mono fun z _ => ?_
    by_contra hz
    exact h ⟨z, hz⟩
  obtain ⟨z₀, hz₀_notBad⟩ := hz₀_exists
  have hz₀_lat : z₀ ∉ L.lattice := fun h => hz₀_notBad (Or.inl (Or.inl (Or.inl h)))
  have hz₀_lead : Polynomial.eval (PeriodPair.weierstrassP L z₀) p_lead ≠ 0 := fun h =>
    hz₀_notBad (Or.inl (Or.inl (Or.inr ⟨hz₀_lat, h⟩)))
  have hz₀_S₁ : ∀ k : Fin (N + 1), β * (z₀ + ((k : ℕ) : ℂ) * l) ∉ L.lattice := fun k h =>
    hz₀_notBad (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩)))
  have hz₀_S₂ : ∀ k : Fin (2 * N + 1),
      2 * β * z₀ + ((k : ℕ) : ℂ) * β * l ∉ L.lattice := fun k h =>
    hz₀_notBad (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩))
  let q : Polynomial ℂ :=
    Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 => PeriodPair.weierstrassP L z₀)) Q
  have hq_coeff : q.coeff N ≠ 0 := by
    rw [Polynomial.coeff_map]
    rw [show MvPolynomial.eval (fun _ : Fin 1 => PeriodPair.weierstrassP L z₀) (Q.coeff N) =
        Polynomial.eval (PeriodPair.weierstrassP L z₀) p_lead from
      MvPolynomial.eval₂_const_uniqueAlgEquiv.symm]
    exact hz₀_lead
  have hq_ne : q ≠ 0 := fun h => hq_coeff (by rw [h, Polynomial.coeff_zero])
  have hq_deg : q.natDegree ≤ N := Polynomial.natDegree_map_le
  have hcard : q.roots.toFinset.card < (Finset.univ : Finset (Fin (N + 1))).card := by
    have h1 : q.roots.toFinset.card ≤ q.natDegree :=
      (Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q)
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  let f : Fin (N + 1) → ℂ := fun k => PeriodPair.weierstrassP L (β * (z₀ + ((k : ℕ) : ℂ) * l))
  have hmaps : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), f k ∈ q.roots.toFinset := by
    intro k _
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr ?_)
    have hkl : ((k : ℕ) : ℂ) * l ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (k : ℤ) hl
    have hzk : z₀ + ((k : ℕ) : ℂ) * l ∉ L.lattice := fun h =>
      hz₀_lat (by simpa using L.lattice.sub_mem h hkl)
    have hper : PeriodPair.weierstrassP L (z₀ + ((k : ℕ) : ℂ) * l) =
        PeriodPair.weierstrassP L z₀ :=
      L.weierstrassP_add_coe z₀ ⟨((k : ℕ) : ℂ) * l, hkl⟩
    rw [Polynomial.IsRoot.def]
    dsimp [q, f]
    rw [hevalQ, ← hper]
    exact hdep (z₀ + ((k : ℕ) : ℂ) * l) hzk (hz₀_S₁ k)
  obtain ⟨k₁, _, k₂, _, hk_ne, hk_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hpair : ∃ a b : Fin (N + 1), (a : ℕ) < (b : ℕ) ∧ f a = f b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk_ne) with hlt | hgt
    · exact ⟨k₁, k₂, hlt, hk_eq⟩
    · exact ⟨k₂, k₁, hgt, hk_eq.symm⟩
  obtain ⟨a, b, hab, hfab⟩ := hpair
  rcases (weierstrassP_eq_iff L _ _ (hz₀_S₁ a) (hz₀_S₁ b)).mp hfab with hsub | hadd
  · have hneg := L.lattice.neg_mem hsub
    let d : ℕ := b.val - a.val
    have hd_eq : ((d : ℕ) : ℂ) * β * l =
        -(β * (z₀ + ((a : ℕ) : ℂ) * l) - β * (z₀ + ((b : ℕ) : ℂ) * l)) := by
      dsimp [d]
      rw [Nat.cast_sub (le_of_lt hab)]
      ring
    have hdl : ((d : ℕ) : ℂ) * β * l ∈ L.lattice := by
      rw [hd_eq]
      exact hneg
    have hdvd : d ∣ Nat.factorial N := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨r, hr⟩ := hdvd
    have hmul : (Nat.factorial N : ℂ) * β * l = (r : ℤ) • (((d : ℕ) : ℂ) * β * l) := by
      have hcast : (Nat.factorial N : ℂ) = ((d : ℕ) : ℂ) * ((r : ℤ) : ℂ) := by
        exact_mod_cast hr
      rw [hcast, zsmul_eq_mul]
      ring
    rw [hmul]
    exact L.lattice.smul_mem (r : ℤ) hdl
  · exfalso
    let k_sum : Fin (2 * N + 1) := ⟨a.val + b.val, by omega⟩
    have hsum_eq : 2 * β * z₀ + ((k_sum : ℕ) : ℂ) * β * l =
        β * (z₀ + ((a : ℕ) : ℂ) * l) + β * (z₀ + ((b : ℕ) : ℂ) * l) := by
      change 2 * β * z₀ + ((a.val + b.val : ℕ) : ℂ) * β * l =
        β * (z₀ + ((a.val : ℕ) : ℂ) * l) + β * (z₀ + ((b.val : ℕ) : ℂ) * l)
      push_cast
      ring
    apply hz₀_S₂ k_sum
    rw [hsum_eq]
    exact hadd

/-- Any nontrivial algebraic relation between `℘(z)` and `℘((L.ω₂ / L.ω₁) * z)` forces
`L.ω₂ / L.ω₁` to satisfy a quadratic equation over `ℤ`. -/
theorem quadratic_tau_of_tauEval_eq_zero
    (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0)
    (hdep : ∀ z : ℂ, z ∉ L.lattice → L.ω₂ / L.ω₁ * z ∉ L.lattice → tauEval L P z = 0) :
    ∃ (m : ℕ) (a b : ℤ), 1 ≤ m ∧
      (m : ℂ) * (L.ω₂ / L.ω₁) ^ 2 = (a : ℂ) + (b : ℂ) * (L.ω₂ / L.ω₁) := by
  obtain ⟨m, hm, hl⟩ := cm_of_weierstrassP_alg_dep L (L.ω₂ / L.ω₁) P hP (fun z h1 h2 => by
    have := hdep z h1 h2
    simpa [tauEval] using this)
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hl L.ω₂ L.ω₂_mem_lattice)
  refine ⟨m, a, b, hm, ?_⟩
  have h1 : L.ω₁ ≠ 0 := omega1_ne_zero L
  field_simp
  field_simp at hab
  linear_combination -hab

end ComplexMultiplicationDependence

section O3Controls

private lemma periodPair_weierstrassP_eq_of_lattice_eq (L₁ L₂ : PeriodPair)
    (h : L₁.lattice = L₂.lattice) (z : ℂ) :
    PeriodPair.weierstrassP L₁ z = PeriodPair.weierstrassP L₂ z := by
  let e : L₁.lattice ≃ L₂.lattice :=
    { toFun := fun x => ⟨x.1, h ▸ x.2⟩
      invFun := fun y => ⟨y.1, h.symm ▸ y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change ∑' l : L₁.lattice, (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2) =
    ∑' l : L₂.lattice, (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← e.tsum_eq]
  rfl

/-- O3 positive control: the square Gaussian lattice satisfies `℘(i * z) = -℘(z)`, so
`cm_of_weierstrassP_alg_dep` admits genuine CM solutions. -/
theorem o3_square_lattice_cm_identity :
    ∀ z : ℂ, PeriodPair.weierstrassP squarePeriodPair (Complex.I * z) =
      -PeriodPair.weierstrassP squarePeriodPair z := by
  intro z
  let L' : PeriodPair := periodPairHomothety squarePeriodPair Complex.I Complex.I_ne_zero
  have hlat : L'.lattice = squarePeriodPair.lattice := by
    refine le_antisymm ?_ ?_
    · rw [PeriodPair.lattice, Submodule.span_le]
      rintro x (rfl | rfl)
      · exact PeriodPair.mem_lattice.mpr ⟨0, 1, by simp [L', periodPairHomothety, squarePeriodPair]⟩
      · exact PeriodPair.mem_lattice.mpr ⟨-1, 0, by simp [L', periodPairHomothety, squarePeriodPair]⟩
    · rw [PeriodPair.lattice, Submodule.span_le]
      rintro x (rfl | rfl)
      · exact PeriodPair.mem_lattice.mpr ⟨0, -1, by simp [L', periodPairHomothety, squarePeriodPair]⟩
      · exact PeriodPair.mem_lattice.mpr ⟨1, 0, by simp [L', periodPairHomothety, squarePeriodPair]⟩
  rw [← periodPair_weierstrassP_eq_of_lattice_eq L' squarePeriodPair hlat (Complex.I * z)]
  change PeriodPair.weierstrassP (periodPairHomothety squarePeriodPair Complex.I Complex.I_ne_zero)
      (Complex.I * z) = -PeriodPair.weierstrassP squarePeriodPair z
  rw [periodPairHomothety_weierstrassP, Complex.I_sq, div_neg, div_one]

/-- O3 negative control: without the `PeriodPair` lattice hypothesis, `(g₂, g₃) ≠ (0, 0)`
does not prevent `g₂ ^ 3 - 27 * g₃ ^ 2 = 0`. -/
theorem o3_discriminant_can_vanish_off_lattice :
    ∃ g₂ g₃ : ℂ, (g₂ ≠ 0 ∨ g₃ ≠ 0) ∧ g₂ ^ 3 - 27 * g₃ ^ 2 = 0 :=
  ⟨3, 1, Or.inl (by norm_num), by norm_num⟩

end O3Controls

end PiTower.Staging.W20A2EllipticValenceAndCmDependence
