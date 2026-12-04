import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import PiTower.Verified.Round8EFunAlgebra

/-
# Wave 33a Leaf N1: Mahler Power-Series Evaluation Toolkit on the Unit Disc

Self-contained evaluation and analytic toolkit for power-diagonal affine Mahler systems over
`ℚ` and `ℂ`, covering `PolyGrowth`, `MahlerSys`, orbit evaluation (`orbitB`, `orbitPt`,
`orbitVal`), the auxiliary series `auxF`, `EvalPS` algebra, disc convergence for polynomially
bounded series, functional-equation coefficient bounds, and orbit iteration.
-/

namespace PiTower.Staging.W33N1MahlerDiscEval

open PiTower.Round8EFunAlgebra (evalC)

/- Shared definitions -/

/-- Polynomially bounded coefficients. -/
def PolyGrowth (f : PowerSeries ℚ) : Prop :=
  ∃ (M : ℝ) (κ : ℕ), ∀ n : ℕ, |((PowerSeries.coeff n f : ℚ) : ℝ)| ≤ M * ((n : ℝ) + 1) ^ κ

/-- The power-diagonal affine Mahler system `f_i(z) = c^{e_i} f_i(z^d) + b_i(z)`. -/
def MahlerSys {r : ℕ} (d : ℕ) (hd : d ≠ 0) (c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ)
    (f : Fin r → PowerSeries ℚ) : Prop :=
  ∀ i, f i = PowerSeries.C ((c : ℚ) ^ e i) * (f i).expand d hd + ((b i : Polynomial ℚ) : PowerSeries ℚ)

/-- `B_{i,k}(α) = ∑_{j<k} c^{e_i j} b_i(α^{d^j})`. -/
noncomputable def orbitB (d c ei : ℕ) (bi : Polynomial ℚ) (α : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range k, (c : ℂ) ^ (ei * j) * Polynomial.aeval (α ^ d ^ j) bi

/-- The `(s, w)` coordinates of the `k`-th orbit point: `none ↦ c^k`, `some i ↦ B_{i,k}(α)`. -/
noncomputable def orbitPt {r : ℕ} (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (α : ℂ)
    (k : ℕ) : Option (Fin r) → ℂ :=
  fun o => o.elim ((c : ℂ) ^ k) fun i => orbitB d c (e i) (b i) α k

/-- Value of `P(z; s, w)` at the `k`-th orbit point `(α^{d^k}, c^k, B_k(α))`. -/
noncomputable def orbitVal {r : ℕ} (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (α : ℂ)
    (P : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) (k : ℕ) : ℂ :=
  (P.map (MvPolynomial.aeval (R := ℚ) (orbitPt d c e b α k)).toRingHom).eval (α ^ d ^ k)

/-- `F(z; s, w) = Q(s^{e_i} f_i(z) + w_i)` as a power series in `z` over `ℚ[s, w]`. -/
noncomputable def auxF {r : ℕ} (e : Fin r → ℕ) (f : Fin r → PowerSeries ℚ) (Q : MvPolynomial (Fin r) ℚ) :
    PowerSeries (MvPolynomial (Option (Fin r)) ℚ) :=
  MvPolynomial.aeval (R := ℚ)
    (fun i => PowerSeries.C ((MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℚ) ^ e i) *
        PowerSeries.map MvPolynomial.C (f i) +
      PowerSeries.C (MvPolynomial.X (some i) : MvPolynomial (Option (Fin r)) ℚ)) Q

/-- Evaluation of a complex power series at a point, with absolute convergence. -/
def EvalPS (S : PowerSeries ℂ) (z v : ℂ) : Prop :=
  Summable (fun n => ‖PowerSeries.coeff n S * z ^ n‖) ∧ ∑' n, PowerSeries.coeff n S * z ^ n = v

/- Algebraic closure of `EvalPS` -/

/-- A constant power series evaluates to its constant value at every point. -/
theorem evalPS_C (a z : ℂ) : EvalPS (PowerSeries.C a) z a := by
  have h0 : ∀ n ∉ ({0} : Finset ℕ), PowerSeries.coeff n (PowerSeries.C a) * z ^ n = 0 := fun n hn => by
    have hne : n ≠ 0 := by simpa using hn
    simp [PowerSeries.coeff_C_of_ne_zero hne]
  exact ⟨summable_of_ne_finset_zero (s := {0}) fun n hn => by simp [h0 n hn],
    by rw [tsum_eq_sum h0]; simp⟩

/-- The indeterminate `X` evaluates to `z` at every point `z`. -/
theorem evalPS_X (z : ℂ) : EvalPS PowerSeries.X z z := by
  have h0 : ∀ n ∉ ({1} : Finset ℕ), PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * z ^ n = 0 :=
    fun n hn => by
      have hne : n ≠ 1 := by simpa using hn
      simp [PowerSeries.coeff_X, hne]
  exact ⟨summable_of_ne_finset_zero (s := {1}) fun n hn => by simp [h0 n hn],
    by rw [tsum_eq_sum h0]; simp⟩

/-- `EvalPS` is closed under addition. -/
theorem evalPS_add {S₁ S₂ : PowerSeries ℂ} {z v₁ v₂ : ℂ} (h₁ : EvalPS S₁ z v₁) (h₂ : EvalPS S₂ z v₂) :
    EvalPS (S₁ + S₂) z (v₁ + v₂) := by
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (h₁.1.add h₂.1), ?_⟩
  · rw [map_add, add_mul]
    exact norm_add_le _ _
  · have heq : (fun n : ℕ => PowerSeries.coeff n (S₁ + S₂) * z ^ n) =
        fun n => PowerSeries.coeff n S₁ * z ^ n + PowerSeries.coeff n S₂ * z ^ n :=
      funext fun n => by rw [map_add, add_mul]
    rw [heq, h₁.1.of_norm.tsum_add h₂.1.of_norm, h₁.2, h₂.2]

/-- `EvalPS` is closed under multiplication via absolute Cauchy products. -/
theorem evalPS_mul {S₁ S₂ : PowerSeries ℂ} {z v₁ v₂ : ℂ} (h₁ : EvalPS S₁ z v₁) (h₂ : EvalPS S₂ z v₂) :
    EvalPS (S₁ * S₂) z (v₁ * v₂) := by
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n (S₁ * S₂) * z ^ n =
      ∑ kl ∈ Finset.antidiagonal n,
        (PowerSeries.coeff kl.1 S₁ * z ^ kl.1) * (PowerSeries.coeff kl.2 S₂ * z ^ kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add]
    ring
  refine ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm h₁.1 h₂.1).congr fun n => ?_, ?_⟩
  · rw [← hcoeff n]
  · rw [tsum_congr hcoeff, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h₁.1 h₂.1,
      h₁.2, h₂.2]

/-- `EvalPS` is closed under natural-number powers. -/
theorem evalPS_pow {S : PowerSeries ℂ} {z v : ℂ} (h : EvalPS S z v) (k : ℕ) : EvalPS (S ^ k) z (v ^ k) := by
  induction k with
  | zero => simpa using evalPS_C 1 z
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact evalPS_mul ih h

/-- `EvalPS` is closed under finite sums. -/
theorem evalPS_sum {ι : Type*} (s : Finset ι) (S : ι → PowerSeries ℂ) (z : ℂ) (v : ι → ℂ)
    (h : ∀ i ∈ s, EvalPS (S i) z (v i)) : EvalPS (∑ i ∈ s, S i) z (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using evalPS_C 0 z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact evalPS_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Evaluation commutes with polynomial expressions in convergent series. -/
theorem evalPS_aeval {ι : Type*} (g : ι → PowerSeries ℂ) (z : ℂ) (v : ι → ℂ)
    (h : ∀ i, EvalPS (g i) z (v i)) (Q : MvPolynomial ι ℂ) :
    EvalPS (MvPolynomial.aeval g Q) z (MvPolynomial.eval v Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C, ← PowerSeries.C_eq_algebraMap]
    exact evalPS_C a z
  | add p q ihp ihq =>
    rw [map_add, map_add]
    exact evalPS_add ihp ihq
  | mul_X p i ihp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    exact evalPS_mul ihp (h i)

/- Unit-disc convergence, expansion, polynomials, and order tail bounds -/

private lemma summable_poly_mul_geom {M : ℝ} (hM : 0 ≤ M) (κ : ℕ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => M * ((n : ℝ) + 1) ^ κ * ρ ^ n) := by
  let ρ' : ℝ := (ρ + 1) / 2
  have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith
  have hρ'_lt : ‖ρ'‖ < 1 := by
    rw [Real.norm_of_nonneg hρ'_pos.le]
    dsimp [ρ']
    linarith
  have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ κ * ρ' ^ (n + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ κ * ρ' ^ n) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one κ hρ'_lt)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h1.mul_left (M / ρ'))
  have hle : ρ ^ n ≤ ρ' ^ n := pow_le_pow_left₀ hρ0 (by dsimp [ρ']; linarith) n
  have heq : (M / ρ') * (((n + 1 : ℕ) : ℝ) ^ κ * ρ' ^ (n + 1)) =
      M * ((n : ℝ) + 1) ^ κ * ρ' ^ n := by
    calc
      (M / ρ') * (((n + 1 : ℕ) : ℝ) ^ κ * ρ' ^ (n + 1))
          = (M * ((n : ℝ) + 1) ^ κ * ρ' ^ n) * (ρ' / ρ') := by
        push_cast
        rw [pow_succ]
        ring
      _ = M * ((n : ℝ) + 1) ^ κ * ρ' ^ n := by
        rw [div_self hρ'_pos.ne', mul_one]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq heq.symm

/-- A rational power series with polynomially bounded coefficients evaluates absolutely to `evalC f z`
on the open unit disc. -/
theorem evalPS_map_of_polyGrowth (f : PowerSeries ℚ) (hf : PolyGrowth f) (z : ℂ) (hz : ‖z‖ < 1) :
    EvalPS (PowerSeries.map (algebraMap ℚ ℂ) f) z (evalC f z) := by
  obtain ⟨M, κ, hM⟩ := hf
  have hM0 : 0 ≤ M := by
    have h0 := hM 0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hs : Summable (fun n : ℕ =>
      ‖PowerSeries.coeff n (PowerSeries.map (algebraMap ℚ ℂ) f) * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_poly_mul_geom hM0 κ (norm_nonneg z) hz)
    rw [PowerSeries.coeff_map, eq_ratCast, norm_mul, norm_pow, Complex.norm_ratCast]
    exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (norm_nonneg z) n)
  refine ⟨hs, ?_⟩
  unfold evalC
  exact tsum_congr fun n => by rw [PowerSeries.coeff_map, eq_ratCast]

private lemma evalPS_map_expand (f : PowerSeries ℚ) (hf : PolyGrowth f) (d : ℕ) (hd : d ≠ 0)
    (z : ℂ) (hz : ‖z‖ < 1) :
    EvalPS (PowerSeries.map (algebraMap ℚ ℂ) (f.expand d hd)) z (evalC f (z ^ d)) := by
  let S := PowerSeries.map (algebraMap ℚ ℂ) (f.expand d hd)
  have hzd : ‖z ^ d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz hd
  have hev := evalPS_map_of_polyGrowth f hf (z ^ d) hzd
  let g : ℕ → ℂ := fun n => PowerSeries.coeff n S * z ^ n
  have hinj : Function.Injective (fun k : ℕ => d * k) := fun _ _ h => mul_left_cancel₀ hd h
  have hcomp : (fun k : ℕ => g (d * k)) =
      fun k : ℕ => PowerSeries.coeff k (PowerSeries.map (algebraMap ℚ ℂ) f) * (z ^ d) ^ k := by
    funext k
    simp only [g, S, PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, pow_mul]
  have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => d * k) := by
    intro n hn
    simp only [Function.mem_support, ne_eq, g, S, PowerSeries.coeff_map] at hn
    by_cases hdvd : d ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      exact ⟨k, rfl⟩
    · simp [PowerSeries.coeff_expand_of_not_dvd d hd f hdvd] at hn
  have hnorm_supp : ∀ n ∉ Set.range (fun k : ℕ => d * k), ‖g n‖ = 0 := fun n hn => by
    have hgn : g n = 0 := by
      by_contra hne
      exact hn (hsupp (Function.mem_support.mpr hne))
    simp [hgn]
  have hcomp_norm : (fun k : ℕ => ‖g (d * k)‖) =
      fun k : ℕ => ‖PowerSeries.coeff k (PowerSeries.map (algebraMap ℚ ℂ) f) * (z ^ d) ^ k‖ := by
    funext k
    rw [congrFun hcomp k]
  refine ⟨(hinj.summable_iff hnorm_supp).mp ?_, ?_⟩
  · rw [Function.comp_def, hcomp_norm]
    exact hev.1
  · rw [← hinj.tsum_eq hsupp, hcomp]
    exact hev.2

/-- Evaluating `f.expand d` at `z` in the open unit disc equals evaluating `f` at `z^d`. -/
theorem evalC_expand (f : PowerSeries ℚ) (hf : PolyGrowth f) (d : ℕ) (hd : d ≠ 0) (z : ℂ) (hz : ‖z‖ < 1) :
    evalC (f.expand d hd) z = evalC f (z ^ d) := by
  have hev := evalPS_map_expand f hf d hd z hz
  change (∑' n, ((PowerSeries.coeff n (f.expand d hd) : ℚ) : ℂ) * z ^ n) = evalC f (z ^ d)
  have hts : (∑' n, ((PowerSeries.coeff n (f.expand d hd) : ℚ) : ℂ) * z ^ n) =
      ∑' n, PowerSeries.coeff n (PowerSeries.map (algebraMap ℚ ℂ) (f.expand d hd)) * z ^ n :=
    tsum_congr fun n => by rw [PowerSeries.coeff_map, eq_ratCast]
  rw [hts, hev.2]

/-- Evaluating a rational polynomial embedded as a power series agrees with `Polynomial.aeval`. -/
theorem evalC_coe_poly (p : Polynomial ℚ) (z : ℂ) :
    evalC ((p : Polynomial ℚ) : PowerSeries ℚ) z = Polynomial.aeval z p :=
  PiTower.Round8EFunAlgebra.evalC_coe p z

private lemma evalPS_map_coe_poly (p : Polynomial ℚ) (z : ℂ) :
    EvalPS (PowerSeries.map (algebraMap ℚ ℂ) ((p : Polynomial ℚ) : PowerSeries ℚ)) z
      (Polynomial.aeval z p) := by
  have h0 : ∀ n ∉ Finset.range (p.natDegree + 1),
      ‖PowerSeries.coeff n
          (PowerSeries.map (algebraMap ℚ ℂ) ((p : Polynomial ℚ) : PowerSeries ℚ)) * z ^ n‖ = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hn), map_zero, zero_mul, norm_zero]
  refine ⟨summable_of_ne_finset_zero h0, ?_⟩
  calc
    ∑' n, PowerSeries.coeff n
          (PowerSeries.map (algebraMap ℚ ℂ) ((p : Polynomial ℚ) : PowerSeries ℚ)) * z ^ n
        = ∑' n, ((PowerSeries.coeff n ((p : Polynomial ℚ) : PowerSeries ℚ) : ℚ) : ℂ) * z ^ n :=
      tsum_congr fun n => by rw [PowerSeries.coeff_map, eq_ratCast]
    _ = evalC ((p : Polynomial ℚ) : PowerSeries ℚ) z := rfl
    _ = Polynomial.aeval z p := evalC_coe_poly p z

/-- Tail bound: a series divisible by `X^p` is `O(|z|^p)`. -/
theorem norm_tsum_le_of_X_pow_dvd (S : PowerSeries ℂ) (p : ℕ) (hS : PowerSeries.X ^ p ∣ S) (ρ : ℝ)
    (hρ : 0 < ρ) (hsum : Summable fun n => ‖PowerSeries.coeff n S‖ * ρ ^ n) (z : ℂ) (hz : ‖z‖ ≤ ρ) :
    ‖∑' n, PowerSeries.coeff n S * z ^ n‖ ≤ (∑' n, ‖PowerSeries.coeff n S‖ * ρ ^ n) * (‖z‖ / ρ) ^ p := by
  have hzero : ∀ n < p, PowerSeries.coeff n S = 0 := PowerSeries.X_pow_dvd_iff.mp hS
  have hle : ∀ n : ℕ,
      ‖PowerSeries.coeff n S * z ^ n‖ ≤ (‖PowerSeries.coeff n S‖ * ρ ^ n) * (‖z‖ / ρ) ^ p := by
    intro n
    by_cases hnp : n < p
    · rw [hzero n hnp, zero_mul, norm_zero]
      positivity
    · have hpn : p ≤ n := Nat.le_of_not_lt hnp
      rw [norm_mul, norm_pow]
      have hdiv_nonneg : 0 ≤ ‖z‖ / ρ := div_nonneg (norm_nonneg z) hρ.le
      have hdiv_le_one : ‖z‖ / ρ ≤ 1 := (div_le_one hρ).mpr hz
      have hpow_le : (‖z‖ / ρ) ^ n ≤ (‖z‖ / ρ) ^ p := pow_le_pow_of_le_one hdiv_nonneg hdiv_le_one hpn
      calc
        ‖PowerSeries.coeff n S‖ * ‖z‖ ^ n
            = ‖PowerSeries.coeff n S‖ * (ρ * (‖z‖ / ρ)) ^ n := by
          rw [mul_div_cancel₀ _ hρ.ne']
        _ = (‖PowerSeries.coeff n S‖ * ρ ^ n) * (‖z‖ / ρ) ^ n := by
          rw [mul_pow, mul_assoc]
        _ ≤ (‖PowerSeries.coeff n S‖ * ρ ^ n) * (‖z‖ / ρ) ^ p :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le n))
  have hdom : Summable fun n : ℕ => (‖PowerSeries.coeff n S‖ * ρ ^ n) * (‖z‖ / ρ) ^ p :=
    hsum.mul_right ((‖z‖ / ρ) ^ p)
  have hsum_z : Summable fun n : ℕ => ‖PowerSeries.coeff n S * z ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hdom
  calc
    ‖∑' n, PowerSeries.coeff n S * z ^ n‖
        ≤ ∑' n, ‖PowerSeries.coeff n S * z ^ n‖ := norm_tsum_le_tsum_norm hsum_z
    _ ≤ ∑' n, (‖PowerSeries.coeff n S‖ * ρ ^ n) * (‖z‖ / ρ) ^ p :=
      hsum_z.tsum_le_tsum hle hdom
    _ = (∑' n, ‖PowerSeries.coeff n S‖ * ρ ^ n) * (‖z‖ / ρ) ^ p :=
      tsum_mul_right

/- System growth and orbit iteration -/

private lemma le_pow_self_of_two_le {d : ℕ} (hd : 2 ≤ d) (m : ℕ) : m ≤ d ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ d ^ m := Nat.one_le_pow m d (by omega)
    have h2 : 2 * d ^ m ≤ d * d ^ m := Nat.mul_le_mul_right _ hd
    rw [pow_succ']
    omega

/-- A solution of the system has polynomially bounded coefficients. -/
theorem polyGrowth_of_mahlerSys {r : ℕ} (d : ℕ) (hd : 2 ≤ d) (c : ℕ) (e : Fin r → ℕ)
    (b : Fin r → Polynomial ℚ) (f : Fin r → PowerSeries ℚ) (hsys : MahlerSys d (by omega) c e b f)
    (i : Fin r) : PolyGrowth (f i) := by
  let D : ℕ := (b i).natDegree
  let M : ℝ := ∑ k ∈ Finset.range (D + 1), |((PowerSeries.coeff k (f i) : ℚ) : ℝ)|
  let κ : ℕ := c ^ e i
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hce_le : (c : ℝ) ^ e i ≤ (d : ℝ) ^ κ := by
    exact_mod_cast le_pow_self_of_two_le hd (c ^ e i)
  have hge1 : ∀ n : ℕ, 1 ≤ n → |((PowerSeries.coeff n (f i) : ℚ) : ℝ)| ≤ M * (n : ℝ) ^ κ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1
      by_cases hnD : n ≤ D
      · have hn_mem : n ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hnD)
        have hleM : |((PowerSeries.coeff n (f i) : ℚ) : ℝ)| ≤ M :=
          Finset.single_le_sum
            (fun k _ => abs_nonneg ((PowerSeries.coeff k (f i) : ℚ) : ℝ)) hn_mem
        have hn1R : (1 : ℝ) ≤ (n : ℝ) ^ κ := one_le_pow₀ (by exact_mod_cast hn1)
        calc
          |((PowerSeries.coeff n (f i) : ℚ) : ℝ)| ≤ M := hleM
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * (n : ℝ) ^ κ := mul_le_mul_of_nonneg_left hn1R hM_nn
      · have hDn : D < n := Nat.lt_of_not_ge hnD
        have hb0 : (b i).coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hDn
        have hcoeff := congrArg (PowerSeries.coeff n) (hsys i)
        rw [map_add, PowerSeries.coeff_C_mul, Polynomial.coeff_coe, hb0, add_zero] at hcoeff
        by_cases hdvd : d ∣ n
        · obtain ⟨q, rfl⟩ := hdvd
          have hq1 : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hqp
            · simp at hn1
            · exact hqp
          have hq_lt : q < d * q := by nlinarith
          rw [PowerSeries.coeff_expand_mul] at hcoeff
          calc
            |((PowerSeries.coeff (d * q) (f i) : ℚ) : ℝ)|
                = |((((c : ℚ) ^ e i * PowerSeries.coeff q (f i)) : ℚ) : ℝ)| := by
              rw [hcoeff]
            _ = (c : ℝ) ^ e i * |((PowerSeries.coeff q (f i) : ℚ) : ℝ)| := by
              push_cast
              rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg c)]
            _ ≤ (d : ℝ) ^ κ * (M * (q : ℝ) ^ κ) :=
              mul_le_mul hce_le (ih q hq_lt hq1) (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg d) κ)
            _ = M * ((d * q : ℕ) : ℝ) ^ κ := by
              push_cast
              rw [mul_pow]
              ring
        · rw [PowerSeries.coeff_expand_of_not_dvd d (by omega) (f i) hdvd, mul_zero] at hcoeff
          rw [hcoeff, Rat.cast_zero, abs_zero]
          exact mul_nonneg hM_nn (pow_nonneg (Nat.cast_nonneg n) κ)
  refine ⟨M, κ, fun n => ?_⟩
  cases n with
  | zero =>
    have h0_mem : 0 ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.succ_pos D)
    have h0le := Finset.single_le_sum
      (fun k _ => abs_nonneg ((PowerSeries.coeff k (f i) : ℚ) : ℝ)) h0_mem
    simpa [M] using h0le
  | succ n =>
    have hstep := hge1 (n + 1) (Nat.succ_pos n)
    have hpow : ((n + 1 : ℕ) : ℝ) ^ κ ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ κ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) κ
    exact hstep.trans (mul_le_mul_of_nonneg_left hpow hM_nn)

/-- Iterated functional equation at a point: `f_i(α) = c^{e_i k} f_i(α^{d^k}) + B_{i,k}(α)`. -/
theorem evalC_iterate {r : ℕ} (d : ℕ) (hd : 2 ≤ d) (c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ)
    (f : Fin r → PowerSeries ℚ) (hsys : MahlerSys d (by omega) c e b f) (α : ℂ) (h1 : ‖α‖ < 1)
    (i : Fin r) (k : ℕ) :
    evalC (f i) α = (c : ℂ) ^ (e i * k) * evalC (f i) (α ^ d ^ k) + orbitB d c (e i) (b i) α k := by
  have hf : PolyGrowth (f i) := polyGrowth_of_mahlerSys d hd c e b f hsys i
  have hd0 : d ≠ 0 := by omega
  have hstep : ∀ z : ℂ, ‖z‖ < 1 →
      evalC (f i) z = (c : ℂ) ^ e i * evalC (f i) (z ^ d) + Polynomial.aeval z (b i) := by
    intro z hz
    have hL : EvalPS (PowerSeries.map (algebraMap ℚ ℂ) (f i)) z (evalC (f i) z) :=
      evalPS_map_of_polyGrowth (f i) hf z hz
    have hC : EvalPS (PowerSeries.C ((c : ℂ) ^ e i)) z ((c : ℂ) ^ e i) :=
      evalPS_C ((c : ℂ) ^ e i) z
    have hE : EvalPS (PowerSeries.map (algebraMap ℚ ℂ) ((f i).expand d hd0)) z (evalC (f i) (z ^ d)) :=
      evalPS_map_expand (f i) hf d hd0 z hz
    have hB : EvalPS (PowerSeries.map (algebraMap ℚ ℂ) ((b i : Polynomial ℚ) : PowerSeries ℚ)) z
        (Polynomial.aeval z (b i)) :=
      evalPS_map_coe_poly (b i) z
    have hR : EvalPS
        (PowerSeries.map (algebraMap ℚ ℂ)
          (PowerSeries.C ((c : ℚ) ^ e i) * (f i).expand d hd0 + ((b i : Polynomial ℚ) : PowerSeries ℚ)))
        z ((c : ℂ) ^ e i * evalC (f i) (z ^ d) + Polynomial.aeval z (b i)) := by
      rw [map_add, map_mul, PowerSeries.map_C]
      have hcast : (algebraMap ℚ ℂ) ((c : ℚ) ^ e i) = (c : ℂ) ^ e i := by simp
      rw [hcast]
      exact evalPS_add (evalPS_mul hC hE) hB
    have hmap := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) (hsys i)
    rw [← hL.2, hmap, hR.2]
  induction k with
  | zero => simp [orbitB]
  | succ k ih =>
    have hdk : ‖α ^ d ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg α) h1 (pow_ne_zero k hd0)
    have hnext := hstep (α ^ d ^ k) hdk
    rw [← pow_mul, ← pow_succ] at hnext
    rw [ih, hnext]
    unfold orbitB
    rw [Finset.sum_range_succ]
    have hpowc : (c : ℂ) ^ (e i * k) * (c : ℂ) ^ e i = (c : ℂ) ^ (e i * (k + 1)) := by
      rw [← pow_add, mul_add, mul_one]
    rw [← hpowc]
    ring

end PiTower.Staging.W33N1MahlerDiscEval
