import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Finsupp.Order
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-
Wave 33 leaf W33-N5a: algebraic dependence over `ℚ[z]` of the solutions of a power-diagonal affine
Mahler system `f_i(z) = c^{e_i} f_i(z^d) + b_i(z)` forces a non-trivial rational linear
combination, with constant coefficients, inside one weight class.

Proof.  Write `σ : z ↦ z^d` and `τ P = P^σ(c^{-e_i}(x_i - b_i))`, so that `(τ P)(f) = σ(P(f))`.
Take a non-zero relation `P` of least degree `D` and, among those, with the fewest monomials of
degree `D`.  For a top coefficient `a` at `ν₀` the relation `λ σ(a) P - a τ P` has fewer top
monomials, so it vanishes: `λ σ(a) P = a τ P`.  This identity is stable under `∂/∂x_i`
(with `λ` replaced by `λ c^{e_i}`), which brings `P` down to an affine form `L`.  Comparing the
coefficient of `x_i`, and evaluating at `f`, gives `ρ σ(a) u = a σ(u)` for `u` a coefficient of `L`
or `u = L(f)`; such `u` is a constant multiple of `a`, and `ρ = 1` when `u ≠ 0`.
-/

namespace PiTower.Staging.W33N5aMahlerSysAlgDep

open Finset

/-- The power-diagonal affine Mahler system `f_i(z) = c^{e_i} f_i(z^d) + b_i(z)`. -/
def MahlerSys {r : ℕ} (d : ℕ) (hd : d ≠ 0) (c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ)
    (f : Fin r → PowerSeries ℚ) : Prop :=
  ∀ i, f i = PowerSeries.C ((c : ℚ) ^ e i) * (f i).expand d hd + ((b i : Polynomial ℚ) : PowerSeries ℚ)

/- ## Twisted eigen-equation in power series -/

private theorem coe_expand (d : ℕ) (hd : d ≠ 0) (p : Polynomial ℚ) :
    ((Polynomial.expand ℚ d p : Polynomial ℚ) : PowerSeries ℚ) = (p : PowerSeries ℚ).expand d hd := by
  ext n
  rw [Polynomial.coeff_coe, Polynomial.coeff_expand (Nat.pos_of_ne_zero hd), PowerSeries.coeff_expand,
    Polynomial.coeff_coe]

private theorem algebraMap_poly (p : Polynomial ℚ) :
    algebraMap (Polynomial ℚ) (PowerSeries ℚ) p = (p : PowerSeries ℚ) := by
  simp [PowerSeries.algebraMap_apply']

private theorem coeff_mul_lead (φ ψ : PowerSeries ℚ) (m n : ℕ)
    (hφ : ∀ i < m, PowerSeries.coeff i φ = 0) (hψ : ∀ j < n, PowerSeries.coeff j ψ = 0) :
    PowerSeries.coeff (m + n) (φ * ψ) = PowerSeries.coeff m φ * PowerSeries.coeff n ψ := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_single (m, n) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only at hij ⊢
    by_cases hi : i < m
    · rw [hφ i hi, zero_mul]
    · have hj : j < n := by
        by_contra hj
        exact hne (by rw [Prod.mk.injEq]; constructor <;> omega)
      rw [hψ j hj, mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : (m, n).1 + (m, n).2 = m + n)) h

private theorem order_eq_of_eigen {d : ℕ} (hd : 2 ≤ d) (A h : PowerSeries ℚ) (hA : A ≠ 0) (hh : h ≠ 0)
    (lam : ℚ) (hlam : lam ≠ 0)
    (heq : PowerSeries.C lam * A.expand d (by omega) * h = A * h.expand d (by omega)) :
    h.order = A.order := by
  have hC : (PowerSeries.C lam : PowerSeries ℚ).order = 0 := by
    have h0 := (PowerSeries.order_eq_nat (φ := (PowerSeries.C lam : PowerSeries ℚ)) (n := 0)).mpr
      ⟨by simpa using hlam, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    simpa using h0
  have H := congrArg PowerSeries.order heq
  rw [PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_expand,
    PowerSeries.order_expand, hC, zero_add] at H
  obtain ⟨m, hm⟩ : ∃ m : ℕ, A.order = m :=
    ⟨A.order.toNat, (ENat.natCast_toNat (ne_of_lt (PowerSeries.order_finite_iff_ne_zero.mpr hA))).symm⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, h.order = n :=
    ⟨h.order.toNat, (ENat.natCast_toNat (ne_of_lt (PowerSeries.order_finite_iff_ne_zero.mpr hh))).symm⟩
  rw [hm, hn, nsmul_eq_mul, nsmul_eq_mul] at H
  rw [hm, hn]
  norm_cast at H ⊢
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    nlinarith [Nat.mul_le_mul_right (k + 1) hd]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    nlinarith [Nat.mul_le_mul_right (k + 1) hd]

/-- A power series `h` with `λ σ(A) h = A σ(h)` is a constant multiple of `A`, and `λ = 1` unless
`h = 0`. -/
private theorem expand_eigen {d : ℕ} (hd : 2 ≤ d) (A h : PowerSeries ℚ) (hA : A ≠ 0) (lam : ℚ)
    (hlam : lam ≠ 0)
    (heq : PowerSeries.C lam * A.expand d (by omega) * h = A * h.expand d (by omega)) :
    ∃ t : ℚ, h = PowerSeries.C t * A ∧ (t ≠ 0 → lam = 1) := by
  by_cases hh : h = 0
  · exact ⟨0, by simp [hh], fun h0 => absurd rfl h0⟩
  have hd0 : d ≠ 0 := by omega
  have hlowE : ∀ (m : ℕ) (φ : PowerSeries ℚ), (∀ i < m, PowerSeries.coeff i φ = 0) →
      ∀ i < d * m, PowerSeries.coeff i (φ.expand d hd0) = 0 := by
    intro m φ hφ i hi
    rw [PowerSeries.coeff_expand]
    split_ifs with hdvd
    · exact hφ _ (Nat.div_lt_of_lt_mul hi)
    · rfl
  have hlowA : ∀ i < A.order.toNat, PowerSeries.coeff i A = 0 :=
    fun i hi => PowerSeries.coeff_of_lt_order_toNat i hi
  have haA : PowerSeries.coeff A.order.toNat A ≠ 0 := PowerSeries.coeff_order hA
  have hord := order_eq_of_eigen hd A h hA hh lam hlam heq
  have hlowh : ∀ i < A.order.toNat, PowerSeries.coeff i h = 0 := fun i hi =>
    PowerSeries.coeff_of_lt_order_toNat i (by rw [hord]; exact hi)
  have hah : PowerSeries.coeff A.order.toNat h ≠ 0 := by
    have h1 := PowerSeries.coeff_order hh
    rwa [hord] at h1
  generalize A.order.toNat = m at hlowA haA hlowh hah
  have hL := congrArg (PowerSeries.coeff (d * m + m)) heq
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_mul_lead _ _ (d * m) m (hlowE m A hlowA) hlowh,
    PowerSeries.coeff_expand_mul, add_comm (d * m) m,
    coeff_mul_lead _ _ m (d * m) hlowA (hlowE m h hlowh), PowerSeries.coeff_expand_mul] at hL
  have hlam1 : lam = 1 := mul_right_cancel₀ (mul_ne_zero haA hah) (by rw [hL, one_mul])
  refine ⟨PowerSeries.coeff m h / PowerSeries.coeff m A, ?_, fun _ => hlam1⟩
  rw [← sub_eq_zero]
  by_contra hne
  have heq' : PowerSeries.C lam * A.expand d (by omega) *
      (h - PowerSeries.C (PowerSeries.coeff m h / PowerSeries.coeff m A) * A) =
      A * (h - PowerSeries.C (PowerSeries.coeff m h / PowerSeries.coeff m A) * A).expand d (by omega) := by
    rw [map_sub, map_mul, PowerSeries.expand_C]
    rw [hlam1, map_one, one_mul] at heq ⊢
    linear_combination heq
  have hord' := order_eq_of_eigen hd A _ hA hne lam hlam heq'
  have hc := PowerSeries.coeff_order hne
  rw [hord'] at hc
  have hAm : A.order.toNat = m := by
    have h1 : A.order = m :=
      PowerSeries.order_eq_nat.mpr ⟨haA, hlowA⟩
    rw [h1]; rfl
  rw [hAm] at hc
  apply hc
  rw [map_sub, PowerSeries.coeff_C_mul, div_mul_cancel₀ _ haA, sub_self]

/- ## Weights of exponent vectors -/

section Weights

variable {r : ℕ}

/-- Total degree of an exponent vector. -/
private def wt (μ : Fin r →₀ ℕ) : ℕ := ∑ i, μ i

private theorem wt_add (μ ν : Fin r →₀ ℕ) : wt (μ + ν) = wt μ + wt ν := by
  simp [wt, Finset.sum_add_distrib]

private theorem wt_single (i : Fin r) (k : ℕ) : wt (Finsupp.single i k) = k := by
  simp [wt, Finsupp.single_apply]

private theorem eq_zero_of_wt_eq_zero {ν : Fin r →₀ ℕ} (h : wt ν = 0) : ν = 0 := by
  ext i
  exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

private theorem eq_single_of_wt_eq_one {ν : Fin r →₀ ℕ} (h : wt ν = 1) :
    ∃ j, ν = Finsupp.single j 1 := by
  have hne : ν ≠ 0 := by
    rintro rfl
    simp [wt] at h
  obtain ⟨j, hj⟩ : ∃ j, ν j ≠ 0 := by
    by_contra hcon
    exact hne (Finsupp.ext fun i => by_contra fun hi => hcon ⟨i, hi⟩)
  have hsplit : ν j + ∑ i ∈ Finset.univ.erase j, ν i = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ j)]; exact h
  refine ⟨j, Finsupp.ext fun k => ?_⟩
  by_cases hk : k = j
  · subst hk
    simp only [Finsupp.single_apply, ↓reduceIte]
    omega
  · have hle : ν k ≤ ∑ i ∈ Finset.univ.erase j, ν i :=
      Finset.single_le_sum (f := fun i => ν i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    have hkj : j ≠ k := fun h => hk h.symm
    simp only [Finsupp.single_apply, hkj, ↓reduceIte]
    omega

end Weights

/- ## Top coefficients of products of affine forms -/

section Top

variable {r : ℕ}

/-- `G` has the single monomial `u x^μ` in degrees `≥ |μ|`. -/
private def TopAt (G : MvPolynomial (Fin r) (Polynomial ℚ)) (μ : Fin r →₀ ℕ) (u : Polynomial ℚ) : Prop :=
  ∀ ν, wt μ ≤ wt ν → G.coeff ν = if ν = μ then u else 0

private theorem topAt_one : TopAt (1 : MvPolynomial (Fin r) (Polynomial ℚ)) 0 1 := by
  intro ν _
  rw [MvPolynomial.coeff_one]
  by_cases h : ν = 0
  · simp [h]
  · simp [h, Ne.symm h]

private theorem topAt_mul {G H : MvPolynomial (Fin r) (Polynomial ℚ)} {μ μ' : Fin r →₀ ℕ}
    {u u' : Polynomial ℚ} (hG : TopAt G μ u) (hH : TopAt H μ' u') :
    TopAt (G * H) (μ + μ') (u * u') := by
  intro ν hν
  rw [wt_add] at hν
  rw [MvPolynomial.coeff_mul]
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal ν,
      G.coeff x.1 * H.coeff x.2 = if x = (μ, μ') then u * u' else 0 := by
    rintro ⟨x1, x2⟩ hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hw : wt x1 + wt x2 = wt ν := by rw [← wt_add]; exact congrArg wt hx
    simp only [Prod.mk.injEq]
    by_cases h1 : wt μ ≤ wt x1
    · rw [hG x1 h1]
      by_cases e1 : x1 = μ
      · have h2 : wt μ' ≤ wt x2 := by rw [e1] at hw; omega
        rw [hH x2 h2]
        by_cases e2 : x2 = μ'
        · simp [e1, e2]
        · simp [e1, e2]
      · simp [e1]
    · have h2 : wt μ' ≤ wt x2 := by omega
      rw [hH x2 h2]
      have e2 : x2 ≠ μ' := by
        intro e
        rw [e] at hw
        omega
      simp [e2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hνeq : ν = μ + μ'
  · subst hνeq
    have hmem : (μ, μ') ∈ Finset.HasAntidiagonal.antidiagonal (μ + μ') :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    simp only [hmem, ↓reduceIte]
  · have hmem : (μ, μ') ∉ Finset.HasAntidiagonal.antidiagonal ν :=
      fun hmem => hνeq (Finset.HasAntidiagonal.mem_antidiagonal.mp hmem).symm
    simp only [hmem, hνeq, ↓reduceIte]

private theorem topAt_affine (u v : Polynomial ℚ) (i : Fin r) :
    TopAt (MvPolynomial.C u * (MvPolynomial.X i - MvPolynomial.C v)) (Finsupp.single i 1) u := by
  intro ν hν
  rw [wt_single] at hν
  have hν0 : ν ≠ 0 := by
    rintro rfl
    simp [wt] at hν
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
    MvPolynomial.coeff_C_of_ne_zero hν0, sub_zero]
  by_cases h : ν = Finsupp.single i 1
  · simp [h]
  · simp [h, Ne.symm h]

private theorem topAt_pow_single {G : MvPolynomial (Fin r) (Polynomial ℚ)} {i : Fin r} {u : Polynomial ℚ}
    (hG : TopAt G (Finsupp.single i 1) u) (k : ℕ) : TopAt (G ^ k) (Finsupp.single i k) (u ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Finsupp.single_zero]
    exact topAt_one
  | succ k ih =>
    rw [pow_succ, pow_succ, Finsupp.single_add]
    exact topAt_mul ih hG

private theorem topAt_prod (g : Fin r → MvPolynomial (Fin r) (Polynomial ℚ)) (u : Fin r → Polynomial ℚ)
    (μ : Fin r →₀ ℕ) (hg : ∀ i, TopAt (g i) (Finsupp.single i 1) (u i)) (s : Finset (Fin r)) :
    TopAt (∏ i ∈ s, g i ^ μ i) (∑ i ∈ s, Finsupp.single i (μ i)) (∏ i ∈ s, u i ^ μ i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Finset.prod_empty]
    exact topAt_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact topAt_mul (topAt_pow_single (hg a) (μ a)) ih

end Top

/- ## The substitution `τ` -/

section Tau

variable {r : ℕ}

/-- `γ_i = c^{-e_i}`. -/
private noncomputable def gam (c : ℕ) (e : Fin r → ℕ) (i : Fin r) : ℚ := ((c : ℚ) ^ e i)⁻¹

/-- The affine form `γ_i (x_i - b_i)`. -/
private noncomputable def gfun (c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (i : Fin r) :
    MvPolynomial (Fin r) (Polynomial ℚ) :=
  MvPolynomial.C (Polynomial.C (gam c e i)) * (MvPolynomial.X i - MvPolynomial.C (b i))

/-- `τ P = P^σ(γ_i (x_i - b_i))`. -/
private noncomputable def tau (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) :
    MvPolynomial (Fin r) (Polynomial ℚ) →+* MvPolynomial (Fin r) (Polynomial ℚ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.expand ℚ d : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ).toRingHom)
    (gfun c e b)

/-- `γ^ν`. -/
private noncomputable def uq (c : ℕ) (e : Fin r → ℕ) (ν : Fin r →₀ ℕ) : ℚ := ∏ i, gam c e i ^ ν i

private theorem gam_ne_zero {c : ℕ} (hc : c ≠ 0) (e : Fin r → ℕ) (i : Fin r) : gam c e i ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc))

private theorem pow_mul_gam {c : ℕ} (hc : c ≠ 0) (e : Fin r → ℕ) (i : Fin r) :
    (c : ℚ) ^ e i * gam c e i = 1 :=
  mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc))

private theorem uq_ne_zero {c : ℕ} (hc : c ≠ 0) (e : Fin r → ℕ) (ν : Fin r →₀ ℕ) : uq c e ν ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (gam_ne_zero hc e i)

private theorem uq_single (c : ℕ) (e : Fin r → ℕ) (i : Fin r) : uq c e (Finsupp.single i 1) = gam c e i := by
  simp [uq, Finsupp.single_apply]

private theorem tau_C (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (p : Polynomial ℚ) :
    tau d c e b (MvPolynomial.C p) = MvPolynomial.C (Polynomial.expand ℚ d p) := by
  simp [tau]

private theorem tau_X (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (i : Fin r) :
    tau d c e b (MvPolynomial.X i) = gfun c e b i := by
  simp [tau]

/-- Coefficients of `τ P` in degrees at least the degree of `P`. -/
private theorem tau_coeff (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ)
    (P : MvPolynomial (Fin r) (Polynomial ℚ)) (D : ℕ) (hP : ∀ μ, D < wt μ → P.coeff μ = 0)
    (ν : Fin r →₀ ℕ) (hν : D ≤ wt ν) :
    (tau d c e b P).coeff ν = Polynomial.C (uq c e ν) * Polynomial.expand ℚ d (P.coeff ν) := by
  classical
  have key : ∀ μ : Fin r →₀ ℕ, TopAt (∏ i, gfun c e b i ^ μ i) μ (Polynomial.C (uq c e μ)) := by
    intro μ
    have h := topAt_prod (gfun c e b) (fun i => Polynomial.C (gam c e i)) μ
      (fun i => topAt_affine _ _ i) Finset.univ
    rw [Finsupp.univ_sum_single] at h
    simpa [uq, map_prod, map_pow] using h
  have hexp : tau d c e b P = ∑ μ ∈ P.support,
      MvPolynomial.C (Polynomial.expand ℚ d (P.coeff μ)) * ∏ i, gfun c e b i ^ μ i := by
    rw [tau, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    rfl
  rw [hexp, MvPolynomial.coeff_sum]
  have hterm : ∀ μ ∈ P.support,
      (MvPolynomial.C (Polynomial.expand ℚ d (P.coeff μ)) * ∏ i, gfun c e b i ^ μ i).coeff ν =
        if ν = μ then Polynomial.C (uq c e ν) * Polynomial.expand ℚ d (P.coeff ν) else 0 := by
    intro μ hμ
    have hμD : wt μ ≤ D := by
      by_contra hcon
      exact (MvPolynomial.mem_support_iff.mp hμ) (hP μ (not_le.mp hcon))
    rw [MvPolynomial.coeff_C_mul, key μ ν (hμD.trans hν)]
    by_cases h : ν = μ
    · subst h
      simp [mul_comm]
    · simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases hmem : ν ∈ P.support
  · simp only [hmem, ↓reduceIte]
  · simp only [hmem, ↓reduceIte]
    rw [MvPolynomial.notMem_support_iff.mp hmem, map_zero, mul_zero]

/-- Chain rule for `τ`. -/
private theorem tau_pderiv (d c : ℕ) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (i : Fin r)
    (P : MvPolynomial (Fin r) (Polynomial ℚ)) :
    MvPolynomial.pderiv i (tau d c e b P) =
      MvPolynomial.C (Polynomial.C (gam c e i)) * tau d c e b (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C p => rw [tau_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero, mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p j hp =>
    rw [map_mul, tau_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hp, map_add, map_mul, map_mul,
      tau_X]
    have hg : MvPolynomial.pderiv i (gfun c e b j) =
        MvPolynomial.C (Polynomial.C (gam c e j)) * MvPolynomial.pderiv i (MvPolynomial.X j) := by
      rw [gfun, MvPolynomial.pderiv_C_mul, map_sub, MvPolynomial.pderiv_C, sub_zero]
    rw [hg]
    by_cases hij : j = i
    · subst hij
      rw [MvPolynomial.pderiv_X_self, map_one]
      ring
    · rw [MvPolynomial.pderiv_X_of_ne hij, map_zero]
      ring

/-- `τ` corresponds to `σ` on values: `(τ P)(f) = σ(P(f))`. -/
private theorem tau_eval {d c : ℕ} (hd : d ≠ 0) (hc : c ≠ 0) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ)
    (f : Fin r → PowerSeries ℚ) (hsys : MahlerSys d hd c e b f) (P : MvPolynomial (Fin r) (Polynomial ℚ)) :
    MvPolynomial.aeval f (tau d c e b P) = (MvPolynomial.aeval f P).expand d hd := by
  have hcomp : (MvPolynomial.aeval f : MvPolynomial (Fin r) (Polynomial ℚ) →ₐ[Polynomial ℚ] PowerSeries ℚ).toRingHom.comp
      (tau d c e b) = (PowerSeries.expand d hd : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ).toRingHom.comp
        (MvPolynomial.aeval f : MvPolynomial (Fin r) (Polynomial ℚ) →ₐ[Polynomial ℚ] PowerSeries ℚ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [tau_C, algebraMap_poly, coe_expand d hd]
    · intro i
      have h1 : f i - ((b i : Polynomial ℚ) : PowerSeries ℚ) =
          PowerSeries.C ((c : ℚ) ^ e i) * (f i).expand d hd := by
        rw [sub_eq_iff_eq_add]
        exact hsys i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tau_X, gfun, map_mul,
        map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X, algebraMap_poly, Polynomial.coe_C, h1]
      rw [← mul_assoc, ← map_mul, mul_comm (gam c e i), pow_mul_gam hc, map_one, one_mul]
  exact RingHom.congr_fun hcomp P

end Tau

/- ## Descent to an affine form -/

section Descent

variable {r : ℕ}

private theorem eig_descend {d c : ℕ} (hc : c ≠ 0) (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ)
    (a : Polynomial ℚ) :
    ∀ D : ℕ, 1 ≤ D → ∀ (P : MvPolynomial (Fin r) (Polynomial ℚ)) (lam : ℚ), lam ≠ 0 →
      (∀ μ, D < wt μ → P.coeff μ = 0) → (∃ ν, wt ν = D ∧ P.coeff ν ≠ 0) →
      MvPolynomial.C (Polynomial.C lam * Polynomial.expand ℚ d a) * P = MvPolynomial.C a * tau d c e b P →
      ∃ (L : MvPolynomial (Fin r) (Polynomial ℚ)) (lam' : ℚ), lam' ≠ 0 ∧
        (∀ μ, 1 < wt μ → L.coeff μ = 0) ∧ (∃ i, L.coeff (Finsupp.single i 1) ≠ 0) ∧
        MvPolynomial.C (Polynomial.C lam' * Polynomial.expand ℚ d a) * L = MvPolynomial.C a * tau d c e b L := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base =>
    intro P lam hlam hdeg ⟨ν, hν, hνc⟩ hE
    obtain ⟨j, rfl⟩ := eq_single_of_wt_eq_one hν
    exact ⟨P, lam, hlam, hdeg, ⟨j, hνc⟩, hE⟩
  | succ D _ ih =>
    intro P lam hlam hdeg ⟨ν, hν, hνc⟩ hE
    obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra hcon
      have h0 : ν = 0 := Finsupp.ext fun i => by_contra fun hi => hcon ⟨i, hi⟩
      rw [h0] at hν
      simp [wt] at hν
    have hle : Finsupp.single i 1 ≤ ν := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hm : ν - Finsupp.single i 1 + Finsupp.single i 1 = ν := tsub_add_cancel_of_le hle
    have hwm : wt (ν - Finsupp.single i 1) = D := by
      have h1 := congrArg wt hm
      rw [wt_add, wt_single, hν] at h1
      omega
    have hcne : (c : ℚ) ^ e i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hc)
    refine ih (MvPolynomial.pderiv i P) (lam * (c : ℚ) ^ e i) (mul_ne_zero hlam hcne) ?_ ?_ ?_
    · intro μ hμ
      rw [MvPolynomial.coeff_pderiv, hdeg (μ + Finsupp.single i 1) (by rw [wt_add, wt_single]; omega),
        zero_mul]
    · refine ⟨ν - Finsupp.single i 1, hwm, ?_⟩
      rw [MvPolynomial.coeff_pderiv, hm]
      exact mul_ne_zero hνc (Nat.cast_add_one_ne_zero _)
    · have hE' := congrArg (MvPolynomial.pderiv i) hE
      rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul, tau_pderiv] at hE'
      have hone : MvPolynomial.C (Polynomial.C ((c : ℚ) ^ e i)) * MvPolynomial.C (Polynomial.C (gam c e i)) =
          (1 : MvPolynomial (Fin r) (Polynomial ℚ)) := by
        rw [← map_mul, ← map_mul, pow_mul_gam hc, map_one, map_one]
      have hsplit : MvPolynomial.C (Polynomial.C (lam * (c : ℚ) ^ e i) * Polynomial.expand ℚ d a) =
          MvPolynomial.C (Polynomial.C ((c : ℚ) ^ e i)) *
            (MvPolynomial.C (Polynomial.C lam * Polynomial.expand ℚ d a) :
              MvPolynomial (Fin r) (Polynomial ℚ)) := by
        rw [← map_mul, map_mul Polynomial.C]
        ring_nf
      rw [hsplit, mul_assoc, hE']
      linear_combination (MvPolynomial.C a * tau d c e b (MvPolynomial.pderiv i P)) * hone

private theorem coeff_add' (A B : MvPolynomial (Fin r) (Polynomial ℚ)) (ν : Fin r →₀ ℕ) :
    (A + B).coeff ν = A.coeff ν + B.coeff ν := by
  rw [AddMonoidAlgebra.coeff_add]
  rfl

/-- An affine polynomial is determined by its constant and linear coefficients. -/
private theorem affine_eq (L : MvPolynomial (Fin r) (Polynomial ℚ)) (hL : ∀ μ, 1 < wt μ → L.coeff μ = 0) :
    L = MvPolynomial.C (L.coeff 0) + ∑ i, MvPolynomial.C (L.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
  classical
  refine MvPolynomial.ext _ _ fun ν => ?_
  rw [coeff_add', MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C]
  rcases Nat.lt_or_ge 1 (wt ν) with h2 | h2
  · have hν0 : (0 : Fin r →₀ ℕ) ≠ ν := by
      rintro rfl
      simp [wt] at h2
    have hνs : ∀ i, Finsupp.single i 1 ≠ ν := by
      rintro i rfl
      rw [wt_single] at h2
      omega
    simp [hL ν h2, hν0, hνs]
  · rcases Nat.eq_zero_or_pos (wt ν) with h0 | h0
    · have hν := eq_zero_of_wt_eq_zero h0
      subst hν
      have hs : ∀ i : Fin r, Finsupp.single i 1 ≠ (0 : Fin r →₀ ℕ) := fun i h => by
        have := congrArg wt h
        rw [wt_single] at this
        simp [wt] at this
      simp [hs]
    · obtain ⟨j, rfl⟩ := eq_single_of_wt_eq_one (by omega : wt ν = 1)
      have hj0 : (0 : Fin r →₀ ℕ) ≠ Finsupp.single j 1 := fun h => by
        have := congrArg wt h
        rw [wt_single] at this
        simp [wt] at this
      simp only [hj0, ↓reduceIte]
      rw [zero_add, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := fun h =>
          hij ((Finsupp.single_left_inj one_ne_zero).mp h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j) h

end Descent

/- ## Main theorem -/

/-- **Dependence forces a rational combination.**  If the solutions `f_1, …, f_r` of the system
`f_i(z) = c^{e_i} f_i(z^d) + b_i(z)` (`d ≥ 2`, `c ≥ 2`) are algebraically dependent over `ℚ[z]`,
then some non-trivial combination `∑ λ_i f_i` with rational constants `λ_i`, supported on indices
of one weight `e_i = w`, is a rational function: `a · ∑ λ_i f_i = p` with `a ≠ 0`. -/
theorem mahlerSys_algDep_imp_rational {r : ℕ} (d : ℕ) (hd : 2 ≤ d) (c : ℕ) (hc : 2 ≤ c)
    (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (f : Fin r → PowerSeries ℚ)
    (hsys : MahlerSys d (by omega) c e b f) (hdep : ¬ AlgebraicIndependent (Polynomial ℚ) f) :
    ∃ (w : ℕ) (lam : Fin r → ℚ) (a p : Polynomial ℚ), a ≠ 0 ∧ (∃ i, lam i ≠ 0) ∧
      (∀ i, lam i ≠ 0 → e i = w) ∧
      ((a : Polynomial ℚ) : PowerSeries ℚ) * ∑ i, PowerSeries.C (lam i) * f i =
        ((p : Polynomial ℚ) : PowerSeries ℚ) := by
  classical
  have hd0 : d ≠ 0 := by omega
  have hc0 : c ≠ 0 := by omega
  -- a non-zero relation
  obtain ⟨P0, hP0ev, hP0ne⟩ : ∃ P : MvPolynomial (Fin r) (Polynomial ℚ),
      MvPolynomial.aeval f P = 0 ∧ P ≠ 0 := by
    by_contra hcon
    exact hdep (algebraicIndependent_iff.mpr fun p hp => by_contra fun hne => hcon ⟨p, hp, hne⟩)
  -- least degree
  have hexD : ∃ D : ℕ, ∃ P : MvPolynomial (Fin r) (Polynomial ℚ), P ≠ 0 ∧ MvPolynomial.aeval f P = 0 ∧
      ∀ μ, D < wt μ → P.coeff μ = 0 :=
    ⟨P0.support.sup wt, P0, hP0ne, hP0ev, fun μ hμ => by
      by_contra h
      exact absurd (Finset.le_sup (f := wt) (MvPolynomial.mem_support_iff.mpr h)) (not_le.mpr hμ)⟩
  have hDspec := Nat.find_spec hexD
  have hDmin : ∀ D' < Nat.find hexD, ¬ ∃ P : MvPolynomial (Fin r) (Polynomial ℚ), P ≠ 0 ∧
      MvPolynomial.aeval f P = 0 ∧ ∀ μ, D' < wt μ → P.coeff μ = 0 := fun D' h => Nat.find_min hexD h
  generalize Nat.find hexD = D at hDspec hDmin
  -- fewest top monomials
  have hexn : ∃ n : ℕ, ∃ P : MvPolynomial (Fin r) (Polynomial ℚ), P ≠ 0 ∧ MvPolynomial.aeval f P = 0 ∧
      (∀ μ, D < wt μ → P.coeff μ = 0) ∧ (P.support.filter fun μ => wt μ = D).card = n := by
    obtain ⟨P, h1, h2, h3⟩ := hDspec
    exact ⟨_, P, h1, h2, h3, rfl⟩
  have hnspec := Nat.find_spec hexn
  have hnmin : ∀ n' < Nat.find hexn, ¬ ∃ P : MvPolynomial (Fin r) (Polynomial ℚ), P ≠ 0 ∧
      MvPolynomial.aeval f P = 0 ∧ (∀ μ, D < wt μ → P.coeff μ = 0) ∧
      (P.support.filter fun μ => wt μ = D).card = n' := fun n' h => Nat.find_min hexn h
  generalize Nat.find hexn = n at hnspec hnmin
  obtain ⟨P, hPne, hPev, hPdeg, hPcard⟩ := hnspec
  -- the top part of `P` is not zero
  obtain ⟨ν0, hν0, hν0c⟩ : ∃ ν, wt ν = D ∧ P.coeff ν ≠ 0 := by
    by_contra hcon
    have hall : ∀ μ, D ≤ wt μ → P.coeff μ = 0 := fun μ hμ => by
      rcases Nat.eq_or_lt_of_le hμ with h | h
      · exact by_contra fun hne => hcon ⟨μ, h.symm, hne⟩
      · exact hPdeg μ h
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · exact hPne (MvPolynomial.ext _ _ fun μ => by
        rw [hall μ (by omega)]; simp)
    · exact hDmin (D - 1) (by omega) ⟨P, hPne, hPev, fun μ hμ => hall μ (by omega)⟩
  -- the degree is positive
  have hD1 : 1 ≤ D := by
    by_contra hcon
    have hD0 : D = 0 := by omega
    subst hD0
    have hPC : P = MvPolynomial.C (P.coeff 0) := by
      refine MvPolynomial.ext _ _ fun μ => ?_
      rw [MvPolynomial.coeff_C]
      by_cases hμ : (0 : Fin r →₀ ℕ) = μ
      · simp only [hμ, ↓reduceIte]
      · simp only [hμ, ↓reduceIte]
        exact hPdeg μ (Nat.pos_of_ne_zero fun h => hμ (eq_zero_of_wt_eq_zero h).symm)
    rw [hPC, MvPolynomial.aeval_C, algebraMap_poly] at hPev
    have h0 : P.coeff 0 = 0 := Polynomial.coe_injective ℚ (by rw [hPev, Polynomial.coe_zero])
    exact hPne (by rw [hPC, h0, map_zero])
  -- the eigen-equation
  have hE : MvPolynomial.C (Polynomial.C (uq c e ν0) * Polynomial.expand ℚ d (P.coeff ν0)) * P =
      MvPolynomial.C (P.coeff ν0) * tau d c e b P := by
    rw [← sub_eq_zero]
    by_contra hQ
    have hQev : MvPolynomial.aeval f (MvPolynomial.C (Polynomial.C (uq c e ν0) *
        Polynomial.expand ℚ d (P.coeff ν0)) * P - MvPolynomial.C (P.coeff ν0) * tau d c e b P) = 0 := by
      rw [map_sub, map_mul (MvPolynomial.aeval f), map_mul (MvPolynomial.aeval f),
        tau_eval hd0 hc0 e b f hsys, hPev, map_zero, mul_zero, mul_zero, sub_zero]
    have hQc : ∀ μ, D ≤ wt μ → (MvPolynomial.C (Polynomial.C (uq c e ν0) *
        Polynomial.expand ℚ d (P.coeff ν0)) * P - MvPolynomial.C (P.coeff ν0) * tau d c e b P).coeff μ =
        Polynomial.C (uq c e ν0) * Polynomial.expand ℚ d (P.coeff ν0) * P.coeff μ -
          P.coeff ν0 * (Polynomial.C (uq c e μ) * Polynomial.expand ℚ d (P.coeff μ)) := by
      intro μ hμ
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        tau_coeff d c e b P D hPdeg μ hμ]
    have hQdeg : ∀ μ, D < wt μ → (MvPolynomial.C (Polynomial.C (uq c e ν0) *
        Polynomial.expand ℚ d (P.coeff ν0)) * P - MvPolynomial.C (P.coeff ν0) * tau d c e b P).coeff μ = 0 := by
      intro μ hμ
      rw [hQc μ hμ.le, hPdeg μ hμ, map_zero]
      ring
    have hsub : ((MvPolynomial.C (Polynomial.C (uq c e ν0) * Polynomial.expand ℚ d (P.coeff ν0)) * P -
        MvPolynomial.C (P.coeff ν0) * tau d c e b P).support.filter fun μ => wt μ = D) ⊆
        (P.support.filter fun μ => wt μ = D).erase ν0 := by
      intro μ hμ
      rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hμ
      obtain ⟨hμc, hμD⟩ := hμ
      rw [hQc μ hμD.ge] at hμc
      rw [Finset.mem_erase, Finset.mem_filter, MvPolynomial.mem_support_iff]
      refine ⟨?_, ?_, hμD⟩
      · rintro rfl
        exact hμc (by ring)
      · intro h0
        exact hμc (by rw [h0, map_zero]; ring)
    have hν0mem : ν0 ∈ P.support.filter fun μ => wt μ = D :=
      Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hν0c, hν0⟩
    have hlt := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hν0mem)
    rw [hPcard] at hlt
    exact hnmin _ hlt ⟨_, hQ, hQev, hQdeg, rfl⟩
  -- descent to an affine form
  obtain ⟨L, lam', hlam', hLdeg, ⟨i0, hi0⟩, hEL⟩ :=
    eig_descend hc0 e b (P.coeff ν0) D hD1 P (uq c e ν0) (uq_ne_zero hc0 e ν0) hPdeg ⟨ν0, hν0, hν0c⟩ hE
  have hA : ((P.coeff ν0 : Polynomial ℚ) : PowerSeries ℚ) ≠ 0 := fun h =>
    hν0c (Polynomial.coe_injective ℚ (by rw [h, Polynomial.coe_zero]))
  -- the linear coefficients
  have hlin : ∀ i, ∃ t : ℚ, L.coeff (Finsupp.single i 1) = Polynomial.C t * P.coeff ν0 ∧
      (t ≠ 0 → lam' * (c : ℚ) ^ e i = 1) := by
    intro i
    have hcne : (c : ℚ) ^ e i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hc0)
    have h1 := congrArg (fun T : MvPolynomial (Fin r) (Polynomial ℚ) => T.coeff (Finsupp.single i 1)) hEL
    simp only [MvPolynomial.coeff_C_mul] at h1
    rw [tau_coeff d c e b L 1 hLdeg _ (by rw [wt_single]), uq_single] at h1
    have h2 : Polynomial.C (lam' * (c : ℚ) ^ e i) * Polynomial.expand ℚ d (P.coeff ν0) *
        L.coeff (Finsupp.single i 1) = P.coeff ν0 * Polynomial.expand ℚ d (L.coeff (Finsupp.single i 1)) := by
      have hone : Polynomial.C ((c : ℚ) ^ e i) * Polynomial.C (gam c e i) = (1 : Polynomial ℚ) := by
        rw [← map_mul, pow_mul_gam hc0, map_one]
      rw [map_mul]
      linear_combination Polynomial.C ((c : ℚ) ^ e i) * h1 +
        (P.coeff ν0 * Polynomial.expand ℚ d (L.coeff (Finsupp.single i 1))) * hone
    have h3 := congrArg (fun q : Polynomial ℚ => (q : PowerSeries ℚ)) h2
    simp only [Polynomial.coe_mul, Polynomial.coe_C, coe_expand d hd0] at h3
    obtain ⟨t, ht, ht1⟩ := expand_eigen hd _ _ hA _ (mul_ne_zero hlam' hcne) h3
    refine ⟨t, Polynomial.coe_injective ℚ ?_, ht1⟩
    rw [ht, Polynomial.coe_mul, Polynomial.coe_C]
  choose t ht ht1 using hlin
  -- the value at `f`
  have hval := congrArg (MvPolynomial.aeval f) hEL
  rw [map_mul (MvPolynomial.aeval f), map_mul (MvPolynomial.aeval f), tau_eval hd0 hc0 e b f hsys,
    MvPolynomial.aeval_C, MvPolynomial.aeval_C, algebraMap_poly, algebraMap_poly, Polynomial.coe_mul,
    Polynomial.coe_C, coe_expand d hd0] at hval
  obtain ⟨t0, ht0, -⟩ := expand_eigen hd _ _ hA lam' hlam' hval
  have hrep := congrArg (MvPolynomial.aeval f) (affine_eq L hLdeg)
  rw [map_add, map_sum, MvPolynomial.aeval_C, algebraMap_poly, ht0] at hrep
  have hsum : ∑ i, MvPolynomial.aeval f (MvPolynomial.C (L.coeff (Finsupp.single i 1)) * MvPolynomial.X i) =
      ((P.coeff ν0 : Polynomial ℚ) : PowerSeries ℚ) * ∑ i, PowerSeries.C (t i) * f i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, algebraMap_poly, ht i, Polynomial.coe_mul,
      Polynomial.coe_C]
    ring
  rw [hsum] at hrep
  refine ⟨e i0, t, P.coeff ν0, Polynomial.C t0 * P.coeff ν0 - L.coeff 0, hν0c, ⟨i0, ?_⟩, ?_, ?_⟩
  · intro h0
    exact hi0 (by rw [ht i0, h0, map_zero, zero_mul])
  · intro i hi
    have h1 := ht1 i hi
    have h2 := ht1 i0 (fun h0 => hi0 (by rw [ht i0, h0, map_zero, zero_mul]))
    have h3 : (c : ℚ) ^ e i = (c : ℚ) ^ e i0 := mul_left_cancel₀ hlam' (h1.trans h2.symm)
    have h4 : c ^ e i = c ^ e i0 := by exact_mod_cast h3
    exact Nat.pow_right_injective hc h4
  · rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C]
    linear_combination -hrep

end PiTower.Staging.W33N5aMahlerSysAlgDep
