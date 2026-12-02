import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8RidoutFiniteSet
import PiTower.Verified.Round8RidoutThreeTermCore

/-
Mahler's 1933 S-unit equation finiteness, Størmer's consecutive smooth integers
theorem, Pillai's exponential equation finiteness, and the Polya-Mahler theorem
that the greatest prime factor of `a ^ n - b ^ n` tends to infinity.
-/

namespace PiTower.Staging.W24B1SUnitPillaiAndGreatestPrimeFactor

open PiTower.Round8RidoutFiniteSet (exists_base_rounding_of_finset_prod_pow)
open PiTower.Round8RidoutThreeTermCore (ridout_three_term_core)

/- Section 1: Seed Exponential Equations and O3 Controls -/

/-- For pairwise coprime bases `a, b, c ≥ 2` the equation `a ^ x + b ^ y = c ^ z` has finitely many
solutions in natural numbers. -/
theorem pow_add_pow_eq_pow_finite :
    ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c → {t : ℕ × ℕ × ℕ | a ^ t.1 + b ^ t.2.1 = c ^ t.2.2}.Finite := by
  intro a b c ha hb hc hab hac hbc
  have hcore := ridout_three_term_core b c a (by omega) (by omega) (by omega) hbc hab.symm hac.symm
    0 0 0 1 le_rfl le_rfl le_rfl le_rfl (by norm_num)
  refine Set.Finite.of_finite_image
    (f := fun t : ℕ × ℕ × ℕ => (a ^ t.1, b ^ t.2.1, c ^ t.2.2)) (hcore.subset ?_) ?_
  · rintro _ ⟨⟨x, y, z⟩, hxyz, rfl⟩
    have hxyz' : a ^ x + b ^ y = c ^ z := hxyz
    refine ⟨Nat.one_le_pow _ _ (by omega), Nat.one_le_pow _ _ (by omega), hxyz',
      Nat.Coprime.pow _ _ hab, ⟨1, x, by simp, by simp⟩, ⟨1, y, by simp, by simp⟩,
      ⟨1, z, by simp, by simp⟩⟩
  · rintro ⟨x, y, z⟩ - ⟨x', y', z'⟩ - hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨h1, h2, h3⟩ := hst
    have e1 : x = x' := Nat.pow_right_injective ha h1
    have e2 : y = y' := Nat.pow_right_injective hb h2
    have e3 : z = z' := Nat.pow_right_injective hc h3
    rw [e1, e2, e3]

/-- O3 control: without coprimality `2 ^ k + 2 ^ k = 2 ^ (k + 1)` gives infinitely many solutions. -/
theorem o3_sunit_equation_needs_coprime :
    ¬ {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ ∀ p : ℕ, p.Prime → p ∣ t.1 * t.2.1 * t.2.2 → p ∈ ({2} : Finset ℕ)}.Finite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((2 ^ k, 2 ^ k, 2 ^ (k + 1)) : ℕ × ℕ × ℕ)) ?_ ?_
  · intro i j hij
    have h : (2 : ℕ) ^ i = 2 ^ j := congrArg (fun t : ℕ × ℕ × ℕ => t.1) hij
    exact Nat.pow_right_injective (le_refl 2) h
  · intro k
    refine ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, ?_, ?_⟩
    · show 2 ^ k + 2 ^ k = 2 ^ (k + 1)
      rw [pow_succ]
      ring
    · intro p hp hdvd
      have hdvd' : p ∣ 2 ^ (k + k + (k + 1)) := by
        have : (2 : ℕ) ^ k * 2 ^ k * 2 ^ (k + 1) = 2 ^ (k + k + (k + 1)) := by ring
        rw [← this]
        exact hdvd
      have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd'
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      simp [hp2]

/-- O3 control: with `c = 0` the equation `4 ^ x = 2 ^ y` has infinitely many solutions. -/
theorem o3_pillai_needs_c_ne_zero :
    ¬ {p : ℕ × ℕ | 4 ^ p.1 = 2 ^ p.2 + 0}.Finite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((k, 2 * k) : ℕ × ℕ)) ?_ ?_
  · intro i j hij
    exact congrArg Prod.fst hij
  · intro k
    show 4 ^ k = 2 ^ (2 * k) + 0
    rw [pow_mul]
    norm_num

/-- O3 control: the bases must be at least `2`; `2 ^ 1 = 1 ^ y + 1` for every `y`. -/
theorem o3_pillai_needs_base_ge_two :
    ¬ {p : ℕ × ℕ | 2 ^ p.1 = 1 ^ p.2 + 1}.Finite := by
  refine Set.infinite_of_injective_forall_mem (f := fun y : ℕ => ((1, y) : ℕ × ℕ)) ?_ ?_
  · intro i j hij
    exact congrArg Prod.snd hij
  · intro y
    simp

/- Section 2: Mahler's S-Unit Equation Finiteness -/

private lemma rpow_le_of_pow_le {w P m C G : ℕ} (hG : 1 ≤ G)
    (h : w ^ G ≤ P ^ (G * G) * m ^ C) :
    (w : ℝ) ≤ (P : ℝ) ^ G * (m : ℝ) ^ ((C : ℝ) / (G : ℝ)) := by
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  have hG_ne : (G : ℝ) ≠ 0 := hG_pos.ne'
  have hR : (w : ℝ) ^ G ≤ (P : ℝ) ^ (G * G) * (m : ℝ) ^ C := by exact_mod_cast h
  have hpow := Real.rpow_le_rpow (by positivity) hR (by positivity : (0 : ℝ) ≤ 1 / (G : ℝ))
  have hlhs : ((w : ℝ) ^ G) ^ (1 / (G : ℝ)) = (w : ℝ) := by
    rw [← Real.rpow_natCast (w : ℝ) G, ← Real.rpow_mul (Nat.cast_nonneg w),
      mul_one_div_cancel hG_ne, Real.rpow_one]
  have hrhs1 : ((P : ℝ) ^ (G * G)) ^ (1 / (G : ℝ)) = (P : ℝ) ^ G := by
    rw [← Real.rpow_natCast (P : ℝ) (G * G), ← Real.rpow_mul (Nat.cast_nonneg P),
      Nat.cast_mul, mul_assoc, mul_one_div_cancel hG_ne, mul_one, Real.rpow_natCast]
  have hrhs2 : ((m : ℝ) ^ C) ^ (1 / (G : ℝ)) = (m : ℝ) ^ ((C : ℝ) / (G : ℝ)) := by
    rw [← Real.rpow_natCast (m : ℝ) C, ← Real.rpow_mul (Nat.cast_nonneg m), mul_one_div]
  rw [hlhs, Real.mul_rpow (by positivity) (by positivity), hrhs1, hrhs2] at hpow
  exact hpow

private lemma coprime_base_of_dvd {P : Finset ℕ} {u v : ℕ} (huv : Nat.Coprime u v)
    (f₁ f₂ : ↥P → ℕ)
    (hf₁ : ∀ p : ↥P, f₁ p = 0 ∨ p.1 ∣ u)
    (hf₂ : ∀ q : ↥P, f₂ q = 0 ∨ q.1 ∣ v) :
    Nat.Coprime (∏ p ∈ P.attach, p.1 ^ f₁ p) (∏ q ∈ P.attach, q.1 ^ f₂ q) := by
  refine Nat.Coprime.prod_left fun p _ => Nat.Coprime.prod_right fun q _ => ?_
  rcases hf₁ p with h1 | h1
  · simp [h1]
  · rcases hf₂ q with h2 | h2
    · simp [h2]
    · exact ((huv.coprime_dvd_left h1).coprime_dvd_right h2).pow (f₁ p) (f₂ q)

private lemma smooth_factor_decomp (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (hn : 1 ≤ n) (hnP : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ P) :
    let G := 4 * Nat.clog 2 (∏ p ∈ P, p) + 1
    ∃ (f : ↥P → Fin (G + 1)) (u k : ℕ),
      (∀ p : ↥P, (f p).1 = 0 ∨ p.1 ∣ n) ∧
      n = u * (∏ p ∈ P.attach, p.1 ^ (f p).1) ^ k ∧
      (u : ℝ) ≤ ((∏ p ∈ P, p : ℕ) : ℝ) ^ G * (n : ℝ) ^ (1 / 4 : ℝ) := by
  intro G
  let P_prod : ℕ := ∏ p ∈ P, p
  let C_P : ℕ := Nat.clog 2 P_prod
  let T : Finset ℕ := n.primeFactors
  have hT_sub : T ⊆ P := by
    intro q hq
    exact hnP q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  have hT_ge2 : ∀ q ∈ T, 2 ≤ q := fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
  have hG : 1 ≤ G := by omega
  obtain ⟨e, k, w, he, hfac, hw⟩ :=
    exists_base_rounding_of_finset_prod_pow T n.factorization G hG hT_ge2
  have hn0 : n ≠ 0 := by omega
  have hprod_n : ∏ q ∈ T, q ^ n.factorization q = n := by
    simpa [T, Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
  let f : ↥P → Fin (G + 1) := fun p =>
    if hp : p.1 ∈ T then ⟨e p.1, Nat.lt_succ_of_le (he p.1 hp)⟩ else 0
  have hf_dvd : ∀ p : ↥P, (f p).1 = 0 ∨ p.1 ∣ n := by
    intro p
    by_cases hp : p.1 ∈ T
    · right
      exact Nat.dvd_of_mem_primeFactors hp
    · left
      simp [f, hp]
  have hbase_eq : ∏ p ∈ P.attach, p.1 ^ (f p).1 = ∏ q ∈ T, q ^ e q := by
    calc
      ∏ p ∈ P.attach, p.1 ^ (f p).1
          = ∏ p ∈ P.attach, (if p.1 ∈ T then p.1 ^ e p.1 else 1) := by
            refine Finset.prod_congr rfl fun p _ => ?_
            dsimp [f]
            split_ifs <;> simp
      _ = ∏ p ∈ P, (if p ∈ T then p ^ e p else 1) :=
          Finset.prod_attach P (fun p => if p ∈ T then p ^ e p else 1)
      _ = ∏ q ∈ T, (if q ∈ T then q ^ e q else 1) :=
          (Finset.prod_subset hT_sub fun p _ hpT => by simp [hpT]).symm
      _ = ∏ q ∈ T, q ^ e q := Finset.prod_congr rfl fun q hq => by simp [hq]
  have hPT_le : ∏ q ∈ T, q ≤ P_prod :=
    Finset.prod_le_prod_of_subset_of_one_le hT_sub fun p hp _ => (hP p hp).one_le
  have hclog_le : Nat.clog 2 (∏ q ∈ T, q) ≤ C_P := Nat.clog_mono_right 2 hPT_le
  have hw_le : w ^ G ≤ P_prod ^ (G * G) * n ^ C_P := by
    rw [hprod_n] at hw
    exact hw.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hPT_le (G * G))
      (Nat.pow_le_pow_right hn hclog_le))
  have hw_real : (w : ℝ) ≤ (P_prod : ℝ) ^ G * (n : ℝ) ^ ((C_P : ℝ) / (G : ℝ)) :=
    rpow_le_of_pow_le hG hw_le
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  have hdiv_le : (C_P : ℝ) / (G : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hG_pos (by norm_num : (0 : ℝ) < 4)]
    have hnat : C_P * 4 ≤ 1 * G := by dsimp [G, C_P, P_prod]; omega
    exact_mod_cast hnat
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_le : (n : ℝ) ^ ((C_P : ℝ) / (G : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hdiv_le
  refine ⟨f, w, k, hf_dvd, ?_, ?_⟩
  · rw [hbase_eq, ← hfac, hprod_n]
  · exact hw_real.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))

/-- Mahler (1933) S-unit equation finiteness: for any finite set `S : Finset ℕ`, there are only
finitely many coprime positive triples `(x, y, z)` with `x + y = z` whose prime factors all lie in `S`. -/
theorem mahler_sunit_equation_finite :
    ∀ S : Finset ℕ, {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧ ∀ p : ℕ, p.Prime → p ∣ t.1 * t.2.1 * t.2.2 → p ∈ S}.Finite := by
  intro S
  let P : Finset ℕ := S.filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let P_prod : ℕ := ∏ p ∈ P, p
  let G : ℕ := 4 * Nat.clog 2 P_prod + 1
  let c : ℝ := (P_prod : ℝ) ^ G
  have hP_prod_ge1 : 1 ≤ P_prod := Finset.one_le_prod fun p hp => (hP p hp).one_le
  have hc : 1 ≤ c := one_le_pow₀ (by exact_mod_cast hP_prod_ge1)
  let baseP : (↥P → Fin (G + 1)) → ℕ := fun f => ∏ p ∈ P.attach, p.1 ^ (f p).1
  have hbase_ge1 : ∀ f, 1 ≤ baseP f := fun f =>
    Finset.one_le_prod fun p _ => Nat.one_le_pow _ _ (hP p.1 p.2).pos
  let Idx := (↥P → Fin (G + 1)) × (↥P → Fin (G + 1)) × (↥P → Fin (G + 1))
  let coreSet : Idx → Set (ℕ × ℕ × ℕ) := fun idx =>
    {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      (∃ u f : ℕ, t.1 = u * (baseP idx.1) ^ f ∧ (u : ℝ) ≤ c * (t.1 : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∃ u l : ℕ, t.2.1 = u * (baseP idx.2.1) ^ l ∧ (u : ℝ) ≤ c * (t.2.1 : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∃ u k : ℕ, t.2.2 = u * (baseP idx.2.2) ^ k ∧ (u : ℝ) ≤ c * (t.2.2 : ℝ) ^ (1 / 4 : ℝ))}
  let copCoreSet : Idx → Set (ℕ × ℕ × ℕ) := fun idx =>
    {t ∈ coreSet idx | Nat.Coprime (baseP idx.2.1) (baseP idx.2.2) ∧
      Nat.Coprime (baseP idx.2.1) (baseP idx.1) ∧
      Nat.Coprime (baseP idx.2.2) (baseP idx.1)}
  have hfin_idx : ∀ idx : Idx, (copCoreSet idx).Finite := by
    intro idx
    by_cases hcop : Nat.Coprime (baseP idx.2.1) (baseP idx.2.2) ∧
        Nat.Coprime (baseP idx.2.1) (baseP idx.1) ∧
        Nat.Coprime (baseP idx.2.2) (baseP idx.1)
    · have hcore := ridout_three_term_core (baseP idx.2.1) (baseP idx.2.2) (baseP idx.1)
        (hbase_ge1 idx.2.1) (hbase_ge1 idx.2.2) (hbase_ge1 idx.1)
        hcop.1 hcop.2.1 hcop.2.2 (1 / 4) (1 / 4) (1 / 4) c
        (by norm_num) (by norm_num) (by norm_num) hc (by norm_num)
      exact hcore.subset fun t ht => ht.1
    · have hempty : copCoreSet idx = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ht => hcop ht.2
      rw [hempty]
      exact Set.finite_empty
  refine (Set.finite_iUnion hfin_idx).subset ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hxyz, hcop_xy, hprimes⟩
  dsimp only at hx hy hxyz hcop_xy hprimes
  have hz : 1 ≤ z := by omega
  have hxP : ∀ p : ℕ, p.Prime → p ∣ x → p ∈ P := fun p hp hdvd =>
    Finset.mem_filter.mpr ⟨hprimes p hp (hdvd.trans ⟨y * z, by ring⟩), hp⟩
  have hyP : ∀ p : ℕ, p.Prime → p ∣ y → p ∈ P := fun p hp hdvd =>
    Finset.mem_filter.mpr ⟨hprimes p hp (hdvd.trans ⟨x * z, by ring⟩), hp⟩
  have hzP : ∀ p : ℕ, p.Prime → p ∣ z → p ∈ P := fun p hp hdvd =>
    Finset.mem_filter.mpr ⟨hprimes p hp (hdvd.trans ⟨x * y, by ring⟩), hp⟩
  obtain ⟨fx, ux, kx, hfx_dvd, hx_eq, hux_bd⟩ := smooth_factor_decomp P hP x hx hxP
  obtain ⟨fy, uy, ky, hfy_dvd, hy_eq, huy_bd⟩ := smooth_factor_decomp P hP y hy hyP
  obtain ⟨fz, uz, kz, hfz_dvd, hz_eq, huz_bd⟩ := smooth_factor_decomp P hP z hz hzP
  have hcop_xz : Nat.Coprime x z := by
    rw [← hxyz]
    exact Nat.coprime_self_add_right.mpr hcop_xy
  have hcop_yz : Nat.Coprime y z := by
    rw [← hxyz]
    exact Nat.coprime_add_self_right.mpr hcop_xy.symm
  have hbyz : Nat.Coprime (baseP fy) (baseP fz) :=
    coprime_base_of_dvd hcop_yz (fun p => (fy p).1) (fun q => (fz q).1) hfy_dvd hfz_dvd
  have hbyx : Nat.Coprime (baseP fy) (baseP fx) :=
    coprime_base_of_dvd hcop_xy.symm (fun p => (fy p).1) (fun q => (fx q).1) hfy_dvd hfx_dvd
  have hbzx : Nat.Coprime (baseP fz) (baseP fx) :=
    coprime_base_of_dvd hcop_xz.symm (fun p => (fz p).1) (fun q => (fx q).1) hfz_dvd hfx_dvd
  refine Set.mem_iUnion.mpr ⟨(fx, fy, fz), ?_⟩
  exact ⟨⟨hx, hy, hxyz, hcop_xy, ⟨ux, kx, hx_eq, hux_bd⟩, ⟨uy, ky, hy_eq, huy_bd⟩,
    ⟨uz, kz, hz_eq, huz_bd⟩⟩, hbyz, hbyx, hbzx⟩

/- Section 3: Størmer's Theorem, Pillai's Equation, and Polya-Mahler Unboundedness -/

/-- Størmer's theorem: for any finite set `S : Finset ℕ`, only finitely many positive integers `n`
have all prime factors of `n * (n + 1)` inside `S`. -/
theorem stormer_smooth_consecutive_finite :
    ∀ S : Finset ℕ, {n : ℕ | 1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ∈ S}.Finite := by
  intro S
  have hmahler := mahler_sunit_equation_finite S
  refine Set.Finite.of_finite_image (f := fun n : ℕ => ((1, n, n + 1) : ℕ × ℕ × ℕ))
    (hmahler.subset ?_) ?_
  · rintro _ ⟨n, ⟨hn, hprimes⟩, rfl⟩
    refine ⟨le_rfl, hn, by dsimp; omega, Nat.coprime_one_left n, fun p hp hdvd => ?_⟩
    exact hprimes p hp (by simpa [one_mul] using hdvd)
  · intro i _ j _ hij
    exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) hij

/-- Weighted Pillai equation finiteness: for integers `a, b ≥ 2` and `u, v, c ≥ 1`, the equation
`u * a ^ x = v * b ^ y + c` has only finitely many solutions `(x, y) : ℕ × ℕ`. -/
theorem pillai_weighted_equation_finite :
    ∀ (a b u v c : ℕ), 2 ≤ a → 2 ≤ b → 1 ≤ u → 1 ≤ v → 1 ≤ c → {p : ℕ × ℕ | u * a ^ p.1 = v * b ^ p.2 + c}.Finite := by
  intro a b u v c ha hb hu hv hc
  let S : Finset ℕ := (u * a * v * b * c).primeFactors
  have hmahler := mahler_sunit_equation_finite S
  let f : ℕ × ℕ → ℕ × (ℕ × ℕ × ℕ) := fun p =>
    let d := Nat.gcd c (v * b ^ p.2)
    (d, (c / d, (v * b ^ p.2) / d, (u * a ^ p.1) / d))
  have hbox_fin : (⋃ d ∈ Finset.Icc 1 c, (fun t : ℕ × ℕ × ℕ => (d, t)) ''
      {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧ ∀ p : ℕ, p.Prime → p ∣ t.1 * t.2.1 * t.2.2 → p ∈ S}).Finite :=
    (Finset.Icc 1 c).finite_toSet.biUnion fun d _ => hmahler.image (fun t => (d, t))
  refine Set.Finite.of_finite_image (f := f) (hbox_fin.subset ?_) ?_
  · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    have hxy' : u * a ^ x = v * b ^ y + c := hxy
    let d : ℕ := Nat.gcd c (v * b ^ y)
    have hd_c : d ∣ c := Nat.gcd_dvd_left c (v * b ^ y)
    have hd_vb : d ∣ v * b ^ y := Nat.gcd_dvd_right c (v * b ^ y)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (v * b ^ y) (by omega)
    have hd_le_c : d ≤ c := Nat.le_of_dvd (by omega) hd_c
    have hvb_pos : 1 ≤ v * b ^ y := Nat.mul_pos hv (Nat.pow_pos (by omega))
    have hc_div_pos : 1 ≤ c / d := by
      have hmul : (c / d) * d = c := Nat.div_mul_cancel hd_c
      rcases Nat.eq_zero_or_pos (c / d) with h0 | hpos
      · rw [h0, zero_mul] at hmul; omega
      · exact hpos
    have hvb_div_pos : 1 ≤ (v * b ^ y) / d := by
      have hmul : ((v * b ^ y) / d) * d = v * b ^ y := Nat.div_mul_cancel hd_vb
      rcases Nat.eq_zero_or_pos ((v * b ^ y) / d) with h0 | hpos
      · rw [h0, zero_mul] at hmul; omega
      · exact hpos
    have hd_ua : d ∣ u * a ^ x := by
      rw [hxy']
      exact dvd_add hd_vb hd_c
    have hsum_div : c / d + (v * b ^ y) / d = (u * a ^ x) / d := by
      apply Nat.mul_left_cancel hd_pos
      rw [Nat.mul_add, Nat.mul_div_cancel' hd_c, Nat.mul_div_cancel' hd_vb, Nat.mul_div_cancel' hd_ua]
      omega
    have hcop_div : Nat.Coprime (c / d) ((v * b ^ y) / d) :=
      Nat.coprime_div_gcd_div_gcd hd_pos
    have hprimes_div : ∀ p : ℕ, p.Prime → p ∣ (c / d) * ((v * b ^ y) / d) * ((u * a ^ x) / d) → p ∈ S := by
      intro p hp hdvd
      have hdvd_full : (c / d) * ((v * b ^ y) / d) * ((u * a ^ x) / d) ∣ c * (v * b ^ y) * (u * a ^ x) :=
        Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd hd_c) (Nat.div_dvd_of_dvd hd_vb))
          (Nat.div_dvd_of_dvd hd_ua)
      have hp_full : p ∣ c * (v * b ^ y) * (u * a ^ x) := hdvd.trans hdvd_full
      have hprod_ne : u * a * v * b * c ≠ 0 := by
        have h1 : 0 < u * a * v * b * c :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu (by omega)) hv) (by omega)) hc
        omega
      have hp_prod : p ∣ u * a * v * b * c := by
        rcases hp.dvd_mul.mp hp_full with hcv | hua
        · rcases hp.dvd_mul.mp hcv with hpc | hvb
          · exact hpc.trans ⟨u * a * v * b, by ring⟩
          · rcases hp.dvd_mul.mp hvb with hpv | hpb
            · exact hpv.trans ⟨u * a * b * c, by ring⟩
            · exact (hp.dvd_of_dvd_pow hpb).trans ⟨u * a * v * c, by ring⟩
        · rcases hp.dvd_mul.mp hua with hpu | hpa
          · exact hpu.trans ⟨a * v * b * c, by ring⟩
          · exact (hp.dvd_of_dvd_pow hpa).trans ⟨u * v * b * c, by ring⟩
      exact Nat.mem_primeFactors.mpr ⟨hp, hp_prod, hprod_ne⟩
    refine Set.mem_iUnion₂.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hd_le_c⟩,
      ⟨(c / d, (v * b ^ y) / d, (u * a ^ x) / d),
        ⟨hc_div_pos, hvb_div_pos, hsum_div, hcop_div, hprimes_div⟩, rfl⟩⟩
  · rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hf
    have h1' : u * a ^ x₁ = v * b ^ y₁ + c := h1
    have h2' : u * a ^ x₂ = v * b ^ y₂ + c := h2
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨hd_eq, -, hvb_eq, hua_eq⟩ := hf
    let d := Nat.gcd c (v * b ^ y₁)
    have hd₁_vb : d ∣ v * b ^ y₁ := Nat.gcd_dvd_right c (v * b ^ y₁)
    have hd₂_vb : d ∣ v * b ^ y₂ := by
      dsimp [d]
      rw [hd_eq]
      exact Nat.gcd_dvd_right c (v * b ^ y₂)
    have hd₁_ua : d ∣ u * a ^ x₁ := by
      rw [h1']
      exact dvd_add hd₁_vb (Nat.gcd_dvd_left c (v * b ^ y₁))
    have hd₂_ua : d ∣ u * a ^ x₂ := by
      rw [h2']
      refine dvd_add hd₂_vb ?_
      dsimp [d]
      rw [hd_eq]
      exact Nat.gcd_dvd_left c (v * b ^ y₂)
    have hvb_full : v * b ^ y₁ = v * b ^ y₂ := by
      calc
        v * b ^ y₁ = ((v * b ^ y₁) / d) * d := (Nat.div_mul_cancel hd₁_vb).symm
        _ = ((v * b ^ y₂) / Nat.gcd c (v * b ^ y₂)) * d := by rw [hvb_eq]
        _ = ((v * b ^ y₂) / d) * d := by rw [← hd_eq]
        _ = v * b ^ y₂ := Nat.div_mul_cancel hd₂_vb
    have hua_full : u * a ^ x₁ = u * a ^ x₂ := by
      calc
        u * a ^ x₁ = ((u * a ^ x₁) / d) * d := (Nat.div_mul_cancel hd₁_ua).symm
        _ = ((u * a ^ x₂) / Nat.gcd c (v * b ^ y₂)) * d := by rw [hua_eq]
        _ = ((u * a ^ x₂) / d) * d := by rw [← hd_eq]
        _ = u * a ^ x₂ := Nat.div_mul_cancel hd₂_ua
    have hy : y₁ = y₂ := Nat.pow_right_injective hb (Nat.mul_left_cancel (by omega : 0 < v) hvb_full)
    have hx : x₁ = x₂ := Nat.pow_right_injective ha (Nat.mul_left_cancel (by omega : 0 < u) hua_full)
    rw [hx, hy]

/-- Pillai's equation finiteness: for integers `a, b ≥ 2` and `c ≥ 1`, the equation
`a ^ x = b ^ y + c` has only finitely many solutions `(x, y) : ℕ × ℕ`. -/
theorem pillai_equation_finite :
    ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → 1 ≤ c → {p : ℕ × ℕ | a ^ p.1 = b ^ p.2 + c}.Finite := by
  intro a b c ha hb hc
  simpa using pillai_weighted_equation_finite a b 1 1 c ha hb le_rfl le_rfl hc

/-- For coprime `1 ≤ b < a` and any finite set `S : Finset ℕ`, only finitely many exponents `n ≥ 1`
have all prime factors of `a ^ n - b ^ n` inside `S`. -/
theorem prime_factors_pow_sub_pow_unbounded :
    ∀ a b : ℕ, 1 ≤ b → b < a → Nat.Coprime a b → ∀ S : Finset ℕ, {n : ℕ | 1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ a ^ n - b ^ n → p ∈ S}.Finite := by
  intro a b hb hba hab S
  let T : Finset ℕ := S ∪ (a * b).primeFactors
  have hmahler := mahler_sunit_equation_finite T
  refine Set.Finite.of_finite_image (f := fun n : ℕ => ((a ^ n - b ^ n, b ^ n, a ^ n) : ℕ × ℕ × ℕ))
    (hmahler.subset ?_) ?_
  · rintro _ ⟨n, ⟨hn, hprimes⟩, rfl⟩
    have hbn_lt : b ^ n < a ^ n := Nat.pow_lt_pow_left hba (by omega : n ≠ 0)
    have hsub_pos : 1 ≤ a ^ n - b ^ n := by omega
    have hbn_pos : 1 ≤ b ^ n := Nat.one_le_pow _ _ hb
    have hsum : (a ^ n - b ^ n) + b ^ n = a ^ n := Nat.sub_add_cancel hbn_lt.le
    have hcop : Nat.Coprime (a ^ n - b ^ n) (b ^ n) := by
      have hpow_cop : Nat.Coprime (a ^ n) (b ^ n) := hab.pow n n
      rw [← hsum] at hpow_cop
      exact Nat.coprime_add_self_left.mp hpow_cop
    have hab_ne : a * b ≠ 0 := by
      have : 0 < a * b := Nat.mul_pos (by omega) hb
      omega
    refine ⟨hsub_pos, hbn_pos, hsum, hcop, fun p hp hdvd => ?_⟩
    rcases hp.dvd_mul.mp hdvd with hleft | hpa
    · rcases hp.dvd_mul.mp hleft with hsub | hpb
      · exact Finset.mem_union_left _ (hprimes p hp hsub)
      · exact Finset.mem_union_right _
          (Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_of_dvd_pow hpb).trans (Dvd.intro_left a rfl), hab_ne⟩)
    · exact Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_of_dvd_pow hpa).trans (Dvd.intro b rfl), hab_ne⟩)
  · intro i _ j _ hij
    have ha2 : 2 ≤ a := by omega
    have ha_eq : a ^ i = a ^ j := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) hij
    exact Nat.pow_right_injective ha2 ha_eq

/-- Polya-Mahler theorem: for any `1 ≤ b < a`, the greatest prime factor of `a ^ n - b ^ n`
tends to infinity as `n → ∞`. -/
theorem polya_mahler_greatest_prime_factor_tendsto :
    ∀ (a b : ℕ), 1 ≤ b → b < a → Filter.Tendsto (fun n : ℕ => (a ^ n - b ^ n).primeFactors.sup id) Filter.atTop Filter.atTop := by
  intro a b hb hba
  rw [Filter.tendsto_atTop_atTop]
  intro M
  let d : ℕ := Nat.gcd a b
  let a' : ℕ := a / d
  let b' : ℕ := b / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a (by omega)
  have ha_eq : a' * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb_eq : b' * d = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hb'_pos : 1 ≤ b' := by
    rcases Nat.eq_zero_or_pos b' with h0 | hpos
    · rw [h0, zero_mul] at hb_eq; omega
    · exact hpos
  have hba' : b' < a' := by
    by_contra hnot
    have hle : a' ≤ b' := Nat.le_of_not_gt hnot
    have : a ≤ b := by rw [← ha_eq, ← hb_eq]; exact Nat.mul_le_mul_right d hle
    omega
  have hcop' : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hfin := prime_factors_pow_sub_pow_unbounded a' b' hb'_pos hba' hcop' (Finset.range M)
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  refine ⟨N₀ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnot_mem : n ∉ {n : ℕ | 1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ a' ^ n - b' ^ n → p ∈ Finset.range M} := by
    intro hmem
    have := hN₀ hmem
    omega
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at hnot_mem
  obtain ⟨p, hp, hpdvd', hp_not_range⟩ := hnot_mem hn1
  have hMp : M ≤ p := by
    rw [Finset.mem_range] at hp_not_range
    omega
  have hdvd_full : a' ^ n - b' ^ n ∣ a ^ n - b ^ n := by
    refine ⟨d ^ n, ?_⟩
    calc
      a ^ n - b ^ n = (a' * d) ^ n - (b' * d) ^ n := by rw [ha_eq, hb_eq]
      _ = a' ^ n * d ^ n - b' ^ n * d ^ n := by rw [mul_pow, mul_pow]
      _ = (a' ^ n - b' ^ n) * d ^ n := (Nat.sub_mul (a' ^ n) (b' ^ n) (d ^ n)).symm
  have hpdvd : p ∣ a ^ n - b ^ n := hpdvd'.trans hdvd_full
  have hsub_ne : a ^ n - b ^ n ≠ 0 := by
    have hlt : b ^ n < a ^ n := Nat.pow_lt_pow_left hba (by omega : n ≠ 0)
    omega
  have hp_mem : p ∈ (a ^ n - b ^ n).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hsub_ne⟩
  exact hMp.trans (Finset.le_sup (f := id) hp_mem)

end PiTower.Staging.W24B1SUnitPillaiAndGreatestPrimeFactor
