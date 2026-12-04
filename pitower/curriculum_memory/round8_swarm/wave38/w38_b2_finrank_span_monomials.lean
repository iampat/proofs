import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Data.Fintype.BigOperators

/-
# Wave 38, leaf B2: monomials in numbers of bounded transcendence degree

Strike 8, track B. If every `x_i` is algebraic over `F(x_s : s ∈ S)`, the monomials of degree at
most `δ` in the `x_i` span an `F`-space of dimension at most `c (δ+1)^|S|`.

Proof. Write `K = F(x_S)` and `W_d` for the `F`-span of the monomials `∏_{s ∈ S} x_s^{u_s}` with
every `u_s ≤ d`, so `dim W_d ≤ (d+1)^|S|` and `W_d W_e ⊆ W_{d+e}`.
1. `K[x]` is a finite `K`-module (the `x_i` are integral over the field `K`); pick a spanning
   family `g_1, …, g_n` and write `x_i g_k = ∑_l c_{ikl} g_l` with `c_{ikl} ∈ K`.
2. The `x_i` are algebraic, not integral, over `F[x_S]`: every element `y` of `K` has a nonzero
   `t ∈ W_D` with `t y ∈ W_D` (induction over the field `K`). One `t ≠ 0` and one `D` serve all
   the finitely many `c_{ikl}`.
3. With `Z_d = W_d · span_F(g)`: multiplication by `t` and by `t x_i` maps `Z_d` into `Z_{d+D}`.
   For a monomial `x^v` with `|v| ≤ δ` this gives `t^δ g_k x^v ∈ Z_{Dδ}` for a fixed `g_k ≠ 0`.
4. Multiplication by `t^δ g_k` is injective, so the span of the monomials has dimension at most
   `dim Z_{Dδ} ≤ n (Dδ+1)^|S| ≤ n (D+1)^|S| (δ+1)^|S|`.

Staged only: not promoted, no CI run.
-/

namespace PiTower.Staging.W38B2FinrankSpanMonomials

noncomputable section

section Filtration

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {m : ℕ}

/-- The monomial `∏_{s ∈ S} x_s^{u_s}` with exponents `u_s ≤ d`. -/
private def boxMono (x : Fin m → L) (S : Finset (Fin m)) (d : ℕ) (u : S → Fin (d + 1)) : L :=
  ∏ s : S, x s ^ (u s : ℕ)

variable (F) in
/-- The `F`-span of the monomials in `x_S` with every exponent at most `d`. -/
private def W (x : Fin m → L) (S : Finset (Fin m)) (d : ℕ) : Submodule F L :=
  Submodule.span F (Set.range (boxMono x S d))

private theorem W_mono (x : Fin m → L) (S : Finset (Fin m)) {d e : ℕ} (h : d ≤ e) :
    W F x S d ≤ W F x S e := by
  refine Submodule.span_mono ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨fun s => Fin.castLE (by omega) (u s), by simp [boxMono]⟩

private theorem one_mem_W (x : Fin m → L) (S : Finset (Fin m)) (d : ℕ) : (1 : L) ∈ W F x S d :=
  Submodule.subset_span ⟨fun _ => 0, by simp [boxMono]⟩

private theorem x_mem_W (x : Fin m → L) (S : Finset (Fin m)) {i : Fin m} (hi : i ∈ S) :
    x i ∈ W F x S 1 := by
  classical
  refine Submodule.subset_span ⟨fun s => if s = ⟨i, hi⟩ then 1 else 0, ?_⟩
  simp only [boxMono]
  rw [Fintype.prod_eq_single ⟨i, hi⟩ (fun s hs => by simp [hs])]
  simp

private theorem algebraMap_mem_W (x : Fin m → L) (S : Finset (Fin m)) (d : ℕ) (r : F) :
    algebraMap F L r ∈ W F x S d := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_W x S d)

private theorem W_mul_le (x : Fin m → L) (S : Finset (Fin m)) (d e : ℕ) :
    W F x S d * W F x S e ≤ W F x S (d + e) := by
  rw [W, W, Submodule.span_mul_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨u', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨fun s => ⟨u s + u' s, by
    have := (u s).isLt; have := (u' s).isLt; omega⟩, ?_⟩
  simp only [boxMono, ← Finset.prod_mul_distrib, ← pow_add]

private theorem mul_mem_W (x : Fin m → L) (S : Finset (Fin m)) {a b : L} {d e f : ℕ}
    (ha : a ∈ W F x S d) (hb : b ∈ W F x S e) (h : d + e ≤ f) : a * b ∈ W F x S f :=
  W_mono x S h (W_mul_le x S d e (Submodule.mul_mem_mul ha hb))

/-- Every element `y` of `F(x_S)` has a nonzero multiplier `t ∈ W_D` with `t y ∈ W_D`. -/
private theorem exists_mul_mem_W (x : Fin m → L) (S : Finset (Fin m)) {y : L}
    (hy : y ∈ IntermediateField.adjoin F (x '' (S : Set (Fin m)))) :
    ∃ t : L, ∃ D : ℕ, t ∈ W F x S D ∧ t ≠ 0 ∧ t * y ∈ W F x S D := by
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact ⟨1, 1, one_mem_W x S 1, one_ne_zero, by rw [one_mul]; exact x_mem_W x S hi⟩
  | algebraMap r =>
    exact ⟨1, 0, one_mem_W x S 0, one_ne_zero, by rw [one_mul]; exact algebraMap_mem_W x S 0 r⟩
  | add y z _ _ hy hz =>
    obtain ⟨t, D, ht, ht0, hty⟩ := hy
    obtain ⟨t', D', ht', ht'0, ht'z⟩ := hz
    refine ⟨t * t', D + D', mul_mem_W x S ht ht' le_rfl, mul_ne_zero ht0 ht'0, ?_⟩
    have e : t * t' * (y + z) = t' * (t * y) + t * (t' * z) := by ring
    rw [e]
    exact add_mem (mul_mem_W x S ht' hty (by omega)) (mul_mem_W x S ht ht'z le_rfl)
  | inv y _ hy =>
    obtain ⟨t, D, ht, ht0, hty⟩ := hy
    by_cases hy0 : y = 0
    · refine ⟨1, 0, one_mem_W x S 0, one_ne_zero, ?_⟩
      rw [hy0, inv_zero, mul_zero]
      exact Submodule.zero_mem _
    · refine ⟨t * y, D, hty, mul_ne_zero ht0 hy0, ?_⟩
      rw [mul_assoc, mul_inv_cancel₀ hy0, mul_one]
      exact ht
  | mul y z _ _ hy hz =>
    obtain ⟨t, D, ht, ht0, hty⟩ := hy
    obtain ⟨t', D', ht', ht'0, ht'z⟩ := hz
    refine ⟨t * t', D + D', mul_mem_W x S ht ht' le_rfl, mul_ne_zero ht0 ht'0, ?_⟩
    have e : t * t' * (y * z) = (t * y) * (t' * z) := by ring
    rw [e]
    exact mul_mem_W x S hty ht'z le_rfl

/-- One common multiplier for a finite family of elements of `F(x_S)`. -/
private theorem exists_mul_mem_W_fin (x : Fin m → L) (S : Finset (Fin m)) {J : Type*}
    [Fintype J] (κ : J → L) (hκ : ∀ j, κ j ∈ IntermediateField.adjoin F (x '' (S : Set (Fin m)))) :
    ∃ t : L, ∃ D : ℕ, t ∈ W F x S D ∧ t ≠ 0 ∧ ∀ j, t * κ j ∈ W F x S D := by
  classical
  have key : ∀ s : Finset J, ∃ t : L, ∃ D : ℕ,
      t ∈ W F x S D ∧ t ≠ 0 ∧ ∀ j ∈ s, t * κ j ∈ W F x S D := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, one_mem_W x S 0, one_ne_zero, fun j hj => by simp at hj⟩
    | insert j s _ ih =>
      obtain ⟨t, D, ht, ht0, hts⟩ := ih
      obtain ⟨t', D', ht', ht'0, ht'j⟩ := exists_mul_mem_W x S (hκ j)
      refine ⟨t * t', D + D', mul_mem_W x S ht ht' le_rfl, mul_ne_zero ht0 ht'0, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | hj'
      · rw [mul_assoc]
        exact mul_mem_W x S ht ht'j le_rfl
      · rw [mul_comm t t', mul_assoc]
        exact mul_mem_W x S ht' (hts j' hj') (by omega)
  obtain ⟨t, D, ht, ht0, h⟩ := key Finset.univ
  exact ⟨t, D, ht, ht0, fun j => h j (Finset.mem_univ j)⟩

variable (F) in
/-- `Z_d = W_d · span_F(g)`. -/
private def Z (x : Fin m → L) (S : Finset (Fin m)) {n : ℕ} (g : Fin n → L) (d : ℕ) :
    Submodule F L :=
  W F x S d * Submodule.span F (Set.range g)

private theorem mul_mem_Z (x : Fin m → L) (S : Finset (Fin m)) {n : ℕ} (g : Fin n → L)
    {a z : L} {d e f : ℕ} (ha : a ∈ W F x S d) (hz : z ∈ Z F x S g e) (h : d + e ≤ f) :
    a * z ∈ Z F x S g f := by
  refine Submodule.mul_induction_on (C := fun z => a * z ∈ Z F x S g f) hz
    (fun w hw y hy => ?_) (fun z₁ z₂ h₁ h₂ => ?_)
  · rw [← mul_assoc]
    exact Submodule.mul_mem_mul (mul_mem_W x S ha hw h) hy
  · rw [mul_add]
    exact add_mem h₁ h₂

variable (F) in
/-- Multiplication by `y` maps `Z_d` into `Z_{d+a}` for every `d`. -/
private def Good (x : Fin m → L) (S : Finset (Fin m)) {n : ℕ} (g : Fin n → L) (a : ℕ) (y : L) :
    Prop :=
  ∀ d z, z ∈ Z F x S g d → y * z ∈ Z F x S g (d + a)

private theorem good_one (x : Fin m → L) (S : Finset (Fin m)) {n : ℕ} (g : Fin n → L) :
    Good F x S g 0 1 := by
  intro d z hz
  rwa [one_mul, add_zero]

private theorem good_mul (x : Fin m → L) (S : Finset (Fin m)) {n : ℕ} (g : Fin n → L)
    {a b : ℕ} {y y' : L} (h₁ : Good F x S g a y) (h₂ : Good F x S g b y') :
    Good F x S g (a + b) (y * y') := by
  intro d z hz
  have h := h₁ (d + b) (y' * z) (h₂ d z hz)
  rw [mul_assoc]
  rwa [show d + (a + b) = d + b + a by omega]

private theorem good_pow (x : Fin m → L) (S : Finset (Fin m)) {n : ℕ} (g : Fin n → L)
    {a : ℕ} {y : L} (h : Good F x S g a y) (k : ℕ) : Good F x S g (a * k) (y ^ k) := by
  induction k with
  | zero =>
    rw [mul_zero, pow_zero]
    exact good_one x S g
  | succ k ih =>
    rw [pow_succ, mul_add_one]
    exact good_mul x S g ih h

private theorem good_prod (x : Fin m → L) (S : Finset (Fin m)) {n : ℕ} (g : Fin n → L)
    {ι : Type*} (a : ι → ℕ) (y : ι → L) (s : Finset ι) (h : ∀ i ∈ s, Good F x S g (a i) (y i)) :
    Good F x S g (∑ i ∈ s, a i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact good_one x S g
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact good_mul x S g (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `dim Z_d ≤ n (d+1)^|S|`. -/
private theorem finrank_le_of_le_Z (x : Fin m → L) (S : Finset (Fin m)) {n : ℕ}
    (g : Fin n → L) (d : ℕ) {V : Submodule F L} (hV : V ≤ Z F x S g d) :
    Module.finrank F V ≤ (d + 1) ^ S.card * n := by
  let h : (S → Fin (d + 1)) × Fin n → L := fun p => boxMono x S d p.1 * g p.2
  have hZ : Z F x S g d ≤ Submodule.span F (Set.range h) := by
    rw [Z, W, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    exact ⟨(u, k), rfl⟩
  have : Module.Finite F (Submodule.span F (Set.range h)) :=
    Module.Finite.span_of_finite F (Set.finite_range h)
  calc Module.finrank F V ≤ Module.finrank F (Submodule.span F (Set.range h)) :=
        Submodule.finrank_mono (hV.trans hZ)
    _ ≤ Fintype.card ((S → Fin (d + 1)) × Fin n) := finrank_range_le_card h
    _ = (d + 1) ^ S.card * n := by
        simp

end Filtration

/-- **Pin B2.** If every `x_i` is algebraic over `F(x_s : s ∈ S)`, the monomials of degree at
most `δ` in the `x_i` span an `F`-space of dimension at most `c (δ+1)^|S|`, with `c` independent
of `δ`. The `x_i` need not be integral over `F[x_S]`: denominators are cleared by a power of one
common multiplier. -/
theorem finrank_span_monomials_le {F L : Type*} [Field F] [Field L] [Algebra F L] {m : ℕ}
    (x : Fin m → L) (S : Finset (Fin m))
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin F (x '' (S : Set (Fin m)))) (x i)) :
    ∃ c : ℕ, ∀ (δ M : ℕ) (e : Fin M ≃ {v : Fin m → ℕ // ∑ i, v i ≤ δ}),
      Module.finrank F (Submodule.span F (Set.range fun μ : Fin M => ∏ i, x i ^ (e μ).1 i)) ≤
        c * (δ + 1) ^ S.card := by
  classical
  set K := IntermediateField.adjoin F (x '' (S : Set (Fin m)))
  -- Step 1: a finite `K`-spanning family of `K[x]` and its structure constants.
  have hfg : (Algebra.adjoin K (Set.range x)).toSubmodule.FG :=
    fg_adjoin_of_finite (Set.finite_range x) (by rintro _ ⟨i, rfl⟩; exact (halg i).isIntegral)
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  have hmem : ∀ y ∈ Algebra.adjoin K (Set.range x), y ∈ Submodule.span K (Set.range g) := by
    intro y hy
    rw [hg]
    exact hy
  have hxg : ∀ p : Fin m × Fin n, x p.1 * g p.2 ∈ Submodule.span K (Set.range g) := by
    intro p
    refine hmem _ (Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨p.1, rfl⟩) ?_)
    have h : g p.2 ∈ Submodule.span K (Set.range g) := Submodule.subset_span ⟨p.2, rfl⟩
    rw [hg] at h
    exact h
  choose c hc using fun p => (Submodule.mem_span_range_iff_exists_fun K).mp (hxg p)
  -- Step 2: one multiplier clears every denominator.
  obtain ⟨t, D, ht, ht0, htc⟩ := exists_mul_mem_W_fin x S
    (fun q : (Fin m × Fin n) × Fin n => ((c q.1 q.2 : K) : L)) (fun q => (c q.1 q.2).2)
  -- Step 3: multiplication by `t` and by `t x_i` raises the filtration of `Z` by `D`.
  have hstep : ∀ i, ∀ y ∈ Submodule.span F (Set.range g), t * x i * y ∈ Z F x S g D := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      rw [mul_assoc, ← hc (i, k), Finset.mul_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← mul_assoc]
      exact Submodule.mul_mem_mul (htc ((i, k), l)) (Submodule.subset_span ⟨l, rfl⟩)
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact add_mem hy hz
    | smul r y _ hy =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hy
  have hgt : Good F x S g D t := fun d z hz => mul_mem_Z x S g ht hz (by omega)
  have hgx : ∀ i, Good F x S g D (t * x i) := by
    intro i d z hz
    refine Submodule.mul_induction_on (C := fun z => t * x i * z ∈ Z F x S g (d + D)) hz
      (fun w hw y hy => ?_) (fun z₁ z₂ h₁ h₂ => ?_)
    · have e : t * x i * (w * y) = w * (t * x i * y) := by ring
      rw [e]
      exact mul_mem_Z x S g hw (hstep i y hy) le_rfl
    · rw [mul_add]
      exact add_mem h₁ h₂
  -- A nonzero member of the spanning family.
  obtain ⟨k₀, hk₀⟩ : ∃ k, g k ≠ 0 := by
    by_contra hcon
    have hall : ∀ k, g k = 0 := fun k => by_contra fun hk => hcon ⟨k, hk⟩
    have h1 : (1 : L) ∈ Submodule.span K (Set.range g) := hmem 1 (Subalgebra.one_mem _)
    have hbot : Submodule.span K (Set.range g) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨k, rfl⟩
      exact hall k
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  have hgk : g k₀ ∈ Z F x S g 0 := by
    have hg' : g k₀ ∈ Submodule.span F (Set.range g) := Submodule.subset_span ⟨k₀, rfl⟩
    have h := Submodule.mul_mem_mul (one_mem_W (F := F) x S 0) hg'
    rwa [one_mul] at h
  -- Step 4: the dimension count.
  refine ⟨n * (D + 1) ^ S.card, fun δ M e => ?_⟩
  set V := Submodule.span F (Set.range fun μ : Fin M => ∏ i, x i ^ (e μ).1 i) with hV
  have hne : t ^ δ * g k₀ ≠ 0 := mul_ne_zero (pow_ne_zero δ ht0) hk₀
  let f : L →ₗ[F] L := LinearMap.mulLeft F (t ^ δ * g k₀)
  have hf : Function.Injective f := fun y y' hyy' => mul_left_cancel₀ hne hyy'
  have hmap : V.map f ≤ Z F x S g (D * δ) := by
    rw [hV, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
    have hv : ∑ i, (e μ).1 i ≤ δ := (e μ).2
    set v := (e μ).1
    have hgood := good_mul x S g (good_pow x S g hgt (δ - ∑ i, v i))
      (good_prod x S g (fun i => D * v i) (fun i => (t * x i) ^ v i) Finset.univ
        fun i _ => good_pow x S g (hgx i) (v i))
    have hz := hgood 0 (g k₀) hgk
    have hidx : 0 + (D * (δ - ∑ i, v i) + ∑ i, D * v i) = D * δ := by
      rw [← Finset.mul_sum, zero_add, ← mul_add, Nat.sub_add_cancel hv]
    have hprod : ∏ i, (t * x i) ^ v i = t ^ (∑ i, v i) * ∏ i, x i ^ v i := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_pow t (x i) (v i)
    have hpow : t ^ (δ - ∑ i, v i) * t ^ (∑ i, v i) = t ^ δ := by
      rw [← pow_add, Nat.sub_add_cancel hv]
    have heq : f (∏ i, x i ^ v i) = t ^ (δ - ∑ i, v i) * (∏ i, (t * x i) ^ v i) * g k₀ := by
      rw [LinearMap.mulLeft_apply, hprod, ← hpow]
      ring
    rw [heq, ← hidx]
    exact hz
  calc Module.finrank F V = Module.finrank F (V.map f) :=
        LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf V)
    _ ≤ (D * δ + 1) ^ S.card * n := finrank_le_of_le_Z x S g (D * δ) hmap
    _ ≤ ((D + 1) * (δ + 1)) ^ S.card * n :=
        Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by nlinarith) S.card)
    _ = n * (D + 1) ^ S.card * (δ + 1) ^ S.card := by
        rw [mul_pow]
        ring

end

end PiTower.Staging.W38B2FinrankSpanMonomials
