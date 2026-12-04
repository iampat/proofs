import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8WeierstrassDifferentialRing

/-
# Jets Along a Polynomial Vector Field

Formalizes polynomial vector-field derivations `vecFieldD Q` on `MvPolynomial (Fin N) ℤ`,
iterated derivative evaluation along analytic solutions `f : Fin N → ℂ → ℂ`,
sharp total-degree and `L^1`-norm growth bounds under `vecFieldD Q`, and
consistency and sharpness controls.
-/

namespace PiTower.Round8PolynomialVectorFieldJets

open Complex Filter Topology
open PiTower.Round8WeierstrassDifferentialRing (weierDZ)

/-- Polynomial vector-field derivation `∑ i, Q i * ∂_i` on `ℤ[X_0, ..., X_{N-1}]`. -/
noncomputable def vecFieldD {N : ℕ} (Q : Fin N → MvPolynomial (Fin N) ℤ) (P : MvPolynomial (Fin N) ℤ) : MvPolynomial (Fin N) ℤ := ∑ i : Fin N, Q i * MvPolynomial.pderiv i P

/-- Integer `L^1` coefficient norm of a multivariate polynomial over `ℤ`. -/
def mvL1 {N : ℕ} (P : MvPolynomial (Fin N) ℤ) : ℤ := ∑ a ∈ P.support, |P.coeff a|

section VectorFieldDerivation

/-- `vecFieldD Q` kills integer constants. -/
lemma vecFieldD_C {N : ℕ} (Q : Fin N → MvPolynomial (Fin N) ℤ) (c : ℤ) :
    vecFieldD Q (MvPolynomial.C c) = 0 := by
  simp [vecFieldD]

/-- `vecFieldD Q` is additive. -/
lemma vecFieldD_add {N : ℕ} (Q : Fin N → MvPolynomial (Fin N) ℤ)
    (A B : MvPolynomial (Fin N) ℤ) :
    vecFieldD Q (A + B) = vecFieldD Q A + vecFieldD Q B := by
  simp only [vecFieldD, map_add, mul_add, Finset.sum_add_distrib]

/-- Leibniz rule for `vecFieldD Q`. -/
lemma vecFieldD_mul {N : ℕ} (Q : Fin N → MvPolynomial (Fin N) ℤ)
    (A B : MvPolynomial (Fin N) ℤ) :
    vecFieldD Q (A * B) = vecFieldD Q A * B + A * vecFieldD Q B := by
  simp only [vecFieldD, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [add_comm (∑ x : Fin N, Q x * (A * (MvPolynomial.pderiv x) B))]
  congr 1
  · simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- `vecFieldD Q` sends the variable `X i` to `Q i`. -/
lemma vecFieldD_X {N : ℕ} (Q : Fin N → MvPolynomial (Fin N) ℤ) (i : Fin N) :
    vecFieldD Q (MvPolynomial.X i) = Q i := by
  classical
  simp only [vecFieldD, MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- First derivative of a polynomial evaluated along a vector-field trajectory. -/
lemma hasDerivAt_aeval_vecFieldD
    (N : ℕ) (Q : Fin N → MvPolynomial (Fin N) ℤ) (f : Fin N → ℂ → ℂ) (U : Set ℂ)
    (hf : ∀ z ∈ U, ∀ i : Fin N,
      HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin N => f j z) (Q i)) z)
    (P : MvPolynomial (Fin N) ℤ) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w : ℂ => MvPolynomial.aeval (fun j : Fin N => f j w) P)
      (MvPolynomial.aeval (fun j : Fin N => f j z) (vecFieldD Q P)) z := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfun : (fun w : ℂ => MvPolynomial.aeval (fun j : Fin N => f j w) (MvPolynomial.C c)) =
        fun _ => (c : ℂ) := by
      ext w
      simp
    rw [hfun, vecFieldD_C, map_zero]
    exact hasDerivAt_const z (c : ℂ)
  | add A B ihA ihB =>
    have hfun : (fun w : ℂ => MvPolynomial.aeval (fun j : Fin N => f j w) (A + B)) =
        fun w : ℂ => MvPolynomial.aeval (fun j : Fin N => f j w) A +
          MvPolynomial.aeval (fun j : Fin N => f j w) B := by
      ext w
      simp [map_add]
    rw [hfun, vecFieldD_add, map_add]
    exact ihA.add ihB
  | mul_X A i ihA =>
    have hfun : (fun w : ℂ => MvPolynomial.aeval (fun j : Fin N => f j w) (A * MvPolynomial.X i)) =
        fun w : ℂ => MvPolynomial.aeval (fun j : Fin N => f j w) A * f i w := by
      ext w
      simp [map_mul]
    rw [hfun, vecFieldD_mul, map_add, map_mul, map_mul, vecFieldD_X]
    simpa [MvPolynomial.aeval_X] using ihA.fun_mul (hf z hz i)

/-- The `t`-th derivative of `P ∘ f` along an open trajectory equals evaluation of `(vecFieldD Q)^[t] P`. -/
theorem iteratedDeriv_aeval_vecFieldD
    (N : ℕ) (Q : Fin N → MvPolynomial (Fin N) ℤ) (f : Fin N → ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i : Fin N,
      HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin N => f j z) (Q i)) z)
    (P : MvPolynomial (Fin N) ℤ) (t : ℕ) (z : ℂ) (hz : z ∈ U) :
    iteratedDeriv t (fun w : ℂ => MvPolynomial.aeval (fun j : Fin N => f j w) P) z =
      MvPolynomial.aeval (fun j : Fin N => f j z) ((vecFieldD Q)^[t] P) := by
  induction t generalizing z with
  | zero =>
    simp
  | succ t ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hev : iteratedDeriv t (fun w : ℂ => MvPolynomial.aeval (fun j : Fin N => f j w) P) =ᶠ[𝓝 z]
        fun w : ℂ => MvPolynomial.aeval (fun j : Fin N => f j w) ((vecFieldD Q)^[t] P) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    exact (hasDerivAt_aeval_vecFieldD N Q f U hf ((vecFieldD Q)^[t] P) hz).deriv

end VectorFieldDerivation

section DegreeAndL1Bounds

/-- `mvL1` is nonnegative. -/
lemma mvL1_nonneg {N : ℕ} (P : MvPolynomial (Fin N) ℤ) : 0 ≤ mvL1 P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Triangle inequality for `mvL1`. -/
lemma mvL1_add_le {N : ℕ} (P R : MvPolynomial (Fin N) ℤ) :
    mvL1 (P + R) ≤ mvL1 P + mvL1 R := by
  classical
  have hsub : ∀ S : MvPolynomial (Fin N) ℤ, S.support ⊆ P.support ∪ R.support →
      (∑ a ∈ P.support ∪ R.support, |S.coeff a|) = mvL1 S := fun S hs =>
    (Finset.sum_subset hs fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]).symm
  unfold mvL1
  calc ∑ a ∈ (P + R).support, |(P + R).coeff a|
      ≤ ∑ a ∈ P.support ∪ R.support, |(P + R).coeff a| :=
        Finset.sum_le_sum_of_subset_of_nonneg MvPolynomial.support_add fun _ _ _ => abs_nonneg _
    _ ≤ ∑ a ∈ P.support ∪ R.support, (|P.coeff a| + |R.coeff a|) :=
        Finset.sum_le_sum fun a _ => by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
          exact abs_add_le (P.coeff a) (R.coeff a)
    _ = mvL1 P + mvL1 R := by
        rw [Finset.sum_add_distrib, hsub P Finset.subset_union_left,
          hsub R Finset.subset_union_right]

/-- `mvL1` of a finite sum is at most the sum of the `mvL1` values. -/
lemma mvL1_sum_le {N : ℕ} {ι : Type*} (S : Finset ι) (g : ι → MvPolynomial (Fin N) ℤ) :
    mvL1 (∑ s ∈ S, g s) ≤ ∑ s ∈ S, mvL1 (g s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mvL1]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (mvL1_add_le _ _).trans (add_le_add le_rfl ih)

/-- `mvL1` of a monomial is at most the absolute value of its coefficient. -/
lemma mvL1_monomial_le {N : ℕ} (b : Fin N →₀ ℕ) (c : ℤ) :
    mvL1 (MvPolynomial.monomial b c) ≤ |c| := by
  by_cases hc : c = 0 <;> simp [mvL1, MvPolynomial.support_monomial, hc]

/-- `mvL1` is submultiplicative. -/
lemma mvL1_mul_le {N : ℕ} (A B : MvPolynomial (Fin N) ℤ) :
    mvL1 (A * B) ≤ mvL1 A * mvL1 B := by
  calc mvL1 (A * B)
      = mvL1 ((∑ a ∈ A.support, MvPolynomial.monomial a (A.coeff a)) *
          (∑ b ∈ B.support, MvPolynomial.monomial b (B.coeff b))) := by
        conv_lhs => rw [A.as_sum, B.as_sum]
    _ = mvL1 (∑ a ∈ A.support, ∑ b ∈ B.support,
          MvPolynomial.monomial (a + b) (A.coeff a * B.coeff b)) := by
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [MvPolynomial.monomial_mul_monomial]
    _ ≤ ∑ a ∈ A.support, mvL1 (∑ b ∈ B.support,
          MvPolynomial.monomial (a + b) (A.coeff a * B.coeff b)) := mvL1_sum_le _ _
    _ ≤ ∑ a ∈ A.support, ∑ b ∈ B.support,
          mvL1 (MvPolynomial.monomial (a + b) (A.coeff a * B.coeff b)) :=
        Finset.sum_le_sum fun a _ => mvL1_sum_le _ _
    _ ≤ ∑ a ∈ A.support, ∑ b ∈ B.support, |A.coeff a * B.coeff b| :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => mvL1_monomial_le _ _
    _ = ∑ a ∈ A.support, ∑ b ∈ B.support, |A.coeff a| * |B.coeff b| := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact abs_mul (A.coeff a) (B.coeff b)
    _ = mvL1 A * mvL1 B := by
        rw [← Finset.sum_mul_sum]
        rfl

private lemma pderiv_eq_sum_monomial {N : ℕ} (i : Fin N) (P : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.pderiv i P =
      ∑ b ∈ P.support, MvPolynomial.monomial (b - Finsupp.single i 1) (P.coeff b * (b i : ℤ)) := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [MvPolynomial.pderiv_monomial]

private lemma totalDegree_pderiv_add_one_le {N : ℕ} (i : Fin N) (P : MvPolynomial (Fin N) ℤ)
    (hp : MvPolynomial.pderiv i P ≠ 0) :
    (MvPolynomial.pderiv i P).totalDegree + 1 ≤ P.totalDegree := by
  have hsupp : (MvPolynomial.pderiv i P).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hp
  have hmem_deg : ∀ a ∈ (MvPolynomial.pderiv i P).support,
      a.sum (fun _ e => e) + 1 ≤ P.totalDegree := by
    intro a ha
    rw [pderiv_eq_sum_monomial] at ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have hne : P.coeff b * (b i : ℤ) ≠ 0 := by
      intro h0
      rw [h0, MvPolynomial.monomial_zero, MvPolynomial.support_zero] at hab
      exact Finset.notMem_empty a hab
    have hbi : 1 ≤ b i := Nat.pos_of_ne_zero fun h0 => hne (by simp [h0])
    have ha_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hab)
    subst ha_eq
    have hsum_eq : (b - Finsupp.single i 1).sum (fun _ e => e) + 1 = b.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have hcoord : ∀ j : Fin N, (b - Finsupp.single i (1 : ℕ)) j + (if j = i then 1 else 0) = b j := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same, ↓reduceIte]
          omega
        · simp [hji]
      calc ∑ j : Fin N, (b - Finsupp.single i (1 : ℕ)) j + 1
          = ∑ j : Fin N, (b - Finsupp.single i (1 : ℕ)) j + ∑ j : Fin N, (if j = i then 1 else 0) := by
            simp
        _ = ∑ j : Fin N, ((b - Finsupp.single i (1 : ℕ)) j + (if j = i then 1 else 0)) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ j : Fin N, b j := Finset.sum_congr rfl fun j _ => hcoord j
    rw [hsum_eq]
    exact MvPolynomial.le_totalDegree hb
  obtain ⟨a0, ha0⟩ := hsupp
  have h1 : 1 ≤ P.totalDegree := by
    have := hmem_deg a0 ha0
    omega
  have hsup : (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun a ha => ?_
    exact Nat.le_sub_of_add_le (hmem_deg a ha)
  omega

private lemma totalDegree_sum_le {N : ℕ} {ι : Type*} (S : Finset ι)
    (g : ι → MvPolynomial (Fin N) ℤ) (D : ℕ) (hg : ∀ s ∈ S, (g s).totalDegree ≤ D) :
    (∑ s ∈ S, g s).totalDegree ≤ D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.sum_insert hs]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact hg s (Finset.mem_insert_self s S)
    · exact ih fun u hu => hg u (Finset.mem_insert_of_mem hu)

/-- `vecFieldD Q` raises the total degree by at most `δ` when each `Q i` has total degree at most `δ + 1`. -/
lemma totalDegree_vecFieldD_le {N : ℕ} (Q : Fin N → MvPolynomial (Fin N) ℤ) (δ : ℕ)
    (hdeg : ∀ i : Fin N, (Q i).totalDegree ≤ δ + 1) (P : MvPolynomial (Fin N) ℤ) :
    (vecFieldD Q P).totalDegree ≤ P.totalDegree + δ := by
  unfold vecFieldD
  refine totalDegree_sum_le Finset.univ _ _ fun i _ => ?_
  by_cases hp : MvPolynomial.pderiv i P = 0
  · simp [hp]
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hq := hdeg i
    have hpd := totalDegree_pderiv_add_one_le i P hp
    omega

/-- The `mvL1` values of the partial derivatives of `P` sum to at most `P.totalDegree * mvL1 P`. -/
lemma sum_mvL1_pderiv_le {N : ℕ} (P : MvPolynomial (Fin N) ℤ) :
    ∑ i : Fin N, mvL1 (MvPolynomial.pderiv i P) ≤ (P.totalDegree : ℤ) * mvL1 P := by
  have hstep : ∀ i : Fin N, mvL1 (MvPolynomial.pderiv i P) ≤
      ∑ b ∈ P.support, |P.coeff b| * (b i : ℤ) := by
    intro i
    rw [pderiv_eq_sum_monomial]
    refine (mvL1_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    refine (mvL1_monomial_le _ _).trans ?_
    simp [abs_mul]
  calc ∑ i : Fin N, mvL1 (MvPolynomial.pderiv i P)
      ≤ ∑ i : Fin N, ∑ b ∈ P.support, |P.coeff b| * (b i : ℤ) :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = ∑ b ∈ P.support, ∑ i : Fin N, |P.coeff b| * (b i : ℤ) := Finset.sum_comm
    _ = ∑ b ∈ P.support, |P.coeff b| * ∑ i : Fin N, (b i : ℤ) := by
        refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ b ∈ P.support, |P.coeff b| * (P.totalDegree : ℤ) := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hnat : ∑ i : Fin N, b i ≤ P.totalDegree := by
          rw [← Finsupp.sum_fintype b (fun _ e => e) (fun _ => rfl)]
          exact MvPolynomial.le_totalDegree hb
        have hcast : (∑ i : Fin N, (b i : ℤ)) ≤ (P.totalDegree : ℤ) := by
          simpa [Nat.cast_sum] using Int.ofNat_le.mpr hnat
        exact mul_le_mul_of_nonneg_left hcast (abs_nonneg _)
    _ = (P.totalDegree : ℤ) * mvL1 P := by
        rw [← Finset.sum_mul, mul_comm]
        rfl

/-- One application of `vecFieldD Q` multiplies `mvL1` by at most `H * P.totalDegree`. -/
lemma mvL1_vecFieldD_le {N : ℕ} (Q : Fin N → MvPolynomial (Fin N) ℤ) (H : ℕ)
    (hl1 : ∀ i : Fin N, mvL1 (Q i) ≤ (H : ℤ)) (P : MvPolynomial (Fin N) ℤ) :
    mvL1 (vecFieldD Q P) ≤ mvL1 P * ((H : ℤ) * (P.totalDegree : ℤ)) := by
  unfold vecFieldD
  calc mvL1 (∑ i : Fin N, Q i * MvPolynomial.pderiv i P)
      ≤ ∑ i : Fin N, mvL1 (Q i * MvPolynomial.pderiv i P) := mvL1_sum_le _ _
    _ ≤ ∑ i : Fin N, mvL1 (Q i) * mvL1 (MvPolynomial.pderiv i P) :=
        Finset.sum_le_sum fun i _ => mvL1_mul_le _ _
    _ ≤ ∑ i : Fin N, (H : ℤ) * mvL1 (MvPolynomial.pderiv i P) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hl1 i) (mvL1_nonneg _)
    _ = (H : ℤ) * ∑ i : Fin N, mvL1 (MvPolynomial.pderiv i P) := (Finset.mul_sum _ _ _).symm
    _ ≤ (H : ℤ) * ((P.totalDegree : ℤ) * mvL1 P) :=
        mul_le_mul_of_nonneg_left (sum_mvL1_pderiv_le P) (Int.natCast_nonneg H)
    _ = mvL1 P * ((H : ℤ) * (P.totalDegree : ℤ)) := by ring

/-- Degree and sharp `L^1`-norm growth under iterated vector-field derivations. -/
theorem vecFieldD_iterate_degree_and_l1_bound
    (N : ℕ) (Q : Fin N → MvPolynomial (Fin N) ℤ) (δ H : ℕ)
    (hdeg : ∀ i : Fin N, (Q i).totalDegree ≤ δ + 1)
    (hl1 : ∀ i : Fin N, mvL1 (Q i) ≤ (H : ℤ))
    (P : MvPolynomial (Fin N) ℤ) (t : ℕ) :
    ((vecFieldD Q)^[t] P).totalDegree ≤ P.totalDegree + t * δ ∧
    mvL1 ((vecFieldD Q)^[t] P) ≤ mvL1 P * ∏ s ∈ Finset.range t, ((H : ℤ) * ((P.totalDegree + s * δ : ℕ) : ℤ)) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rcases ih with ⟨ih_deg, ih_l1⟩
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · have h1 := totalDegree_vecFieldD_le Q δ hdeg ((vecFieldD Q)^[t] P)
      rw [Nat.add_mul, one_mul]
      omega
    · have hstep := mvL1_vecFieldD_le Q H hl1 ((vecFieldD Q)^[t] P)
      have hdeg_cast : (((vecFieldD Q)^[t] P).totalDegree : ℤ) ≤ ((P.totalDegree + t * δ : ℕ) : ℤ) :=
        Int.ofNat_le.mpr ih_deg
      have hfac_nonneg : (0 : ℤ) ≤ (H : ℤ) * ((P.totalDegree + t * δ : ℕ) : ℤ) := by positivity
      calc mvL1 (vecFieldD Q ((vecFieldD Q)^[t] P))
          ≤ mvL1 ((vecFieldD Q)^[t] P) * ((H : ℤ) * (((vecFieldD Q)^[t] P).totalDegree : ℤ)) := hstep
        _ ≤ mvL1 ((vecFieldD Q)^[t] P) * ((H : ℤ) * ((P.totalDegree + t * δ : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdeg_cast (Int.natCast_nonneg H))
              (mvL1_nonneg _)
        _ ≤ (mvL1 P * ∏ s ∈ Finset.range t, ((H : ℤ) * ((P.totalDegree + s * δ : ℕ) : ℤ))) *
              ((H : ℤ) * ((P.totalDegree + t * δ : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_right ih_l1 hfac_nonneg
        _ = mvL1 P * ∏ s ∈ Finset.range (t + 1), ((H : ℤ) * ((P.totalDegree + s * δ : ℕ) : ℤ)) := by
            rw [Finset.prod_range_succ, mul_assoc]

end DegreeAndL1Bounds

section O3Controls

/-- O3 control: `weierDZ` coincides pointwise with `vecFieldD` on the Weierstrass polynomial vector field. -/
theorem o3_weierDZ_eq_vecFieldD :
    ∀ P : MvPolynomial (Fin 4) ℤ,
      weierDZ P = vecFieldD (fun i : Fin 4 =>
        if i = 0 then 1
        else if i = 1 then MvPolynomial.X 2
        else if i = 2 then 6 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 3
        else 0) P := by
  intro P
  simp only [weierDZ, vecFieldD, Fin.sum_univ_four]
  simp [Fin.ext_iff]

private lemma pderiv_X_pow_zero (n : ℕ) :
    MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.X 0 ^ (n + 1) : MvPolynomial (Fin 1) ℤ) =
      MvPolynomial.C ((n + 1 : ℕ) : ℤ) * MvPolynomial.X 0 ^ n := by
  induction n with
  | zero => simp [MvPolynomial.pderiv_X]
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, MvPolynomial.pderiv_X]
    simp only [Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one, Nat.cast_succ, map_add, map_one]
    ring

/-- O3 control: the quadratic ODE `y' = y^2` hits the exact factorial degree and `L^1`-norm growth bound. -/
theorem o3_vecFieldD_quadratic_sharp :
    ∀ t : ℕ,
      (vecFieldD (fun _ : Fin 1 => (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ^ 2))^[t]
          (MvPolynomial.X 0) =
        MvPolynomial.C (t.factorial : ℤ) * MvPolynomial.X 0 ^ (t + 1) := by
  intro t
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [vecFieldD, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton]
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
      pderiv_X_pow_zero]
    have hfac : ((t + 1).factorial : ℤ) = (t.factorial : ℤ) * ((t + 1 : ℕ) : ℤ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, map_mul]
    ring

/-- O3 control: the exponential vector field `(1, y)` preserves linear factor growth `(x + t) * y`. -/
theorem o3_vecFieldD_exp_example :
    ∀ t : ℕ,
      (vecFieldD (fun i : Fin 2 => if i = 0 then 1 else MvPolynomial.X 1))^[t]
          (MvPolynomial.X 0 * MvPolynomial.X 1) =
        (MvPolynomial.X 0 + MvPolynomial.C (t : ℤ)) * MvPolynomial.X 1 := by
  intro t
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [vecFieldD, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul]
    simp only [Derivation.leibniz, map_add, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
      Pi.single_apply, Fin.isValue, Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.zero_ne_one,
      Nat.one_ne_zero, ↓reduceIte, add_zero, smul_eq_mul, mul_one]
    rw [Nat.cast_succ, map_add, map_one]
    ring

end O3Controls

end PiTower.Round8PolynomialVectorFieldJets
