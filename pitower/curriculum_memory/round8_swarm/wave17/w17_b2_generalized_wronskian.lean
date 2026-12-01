import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PiTower.Verified.Round8RothLemmaBivariate

/-
# Generalized Wronskian in `n` Variables

This module proves the generalized Wronskian nonvanishing theorem over a field
of characteristic zero via Kronecker substitution, the multivariate chain rule,
and row multilinearity of the determinant, together with a characteristic-two
counterexample.
-/

namespace PiTower.Staging.W17B2GeneralizedWronskian

noncomputable section

open scoped Polynomial

/- Section 1: Univariate Ordinary Wronskian Nonvanishing -/

/-- The ordinary univariate Wronskian determinant of `K`-linearly independent
polynomials is nonzero when `CharZero K`. -/
theorem ordinaryWronskian_ne_zero {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {g : Fin k → K[X]} (hli : LinearIndependent K g) :
    Matrix.det (Matrix.of fun u v : Fin k => Polynomial.derivative^[u.val] (g v)) ≠ 0 := by
  let H : Matrix (Fin k) (Fin k) K[X] :=
    Matrix.of fun u v : Fin k => Polynomial.hasseDeriv u.val (g v)
  have hrow :
      (Matrix.of fun u v : Fin k => Polynomial.derivative^[u.val] (g v)) =
        Matrix.of fun u v : Fin k => Polynomial.C (u.val.factorial : K) * H u v := by
    refine Matrix.ext fun u v => ?_
    have hfac := congr_fun (Polynomial.factorial_smul_hasseDeriv u.val) (g v)
    rw [LinearMap.smul_apply, nsmul_eq_mul, ← Polynomial.C_eq_natCast] at hfac
    exact hfac.symm
  rw [hrow, Matrix.det_mul_column]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun u _ => ?_)
    (PiTower.Round8RothLemmaBivariate.hasseWronskian_ne_zero hli)
  exact Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u.val))

/- Section 2: Kronecker Substitution and Base-D Injectivity -/

/-- Base-`D` Kronecker exponent associated to a multi-index `a : Fin n →₀ ℕ`. -/
def kroneckerExp (n D : ℕ) (a : Fin n →₀ ℕ) : ℕ :=
  ∑ h : Fin n, a h * D ^ (h : ℕ)

/-- Kronecker substitution sending `X h` to `t ^ (D ^ h)`. -/
def kroneckerHom (K : Type*) [CommSemiring K] (n D : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] K[X] :=
  MvPolynomial.aeval (fun h : Fin n => (Polynomial.X : K[X]) ^ (D ^ (h : ℕ)))

private lemma baseD_sum_inj :
    ∀ {n D : ℕ} {e₁ e₂ : Fin n → ℕ},
      (∀ h : Fin n, e₁ h < D) → (∀ h : Fin n, e₂ h < D) →
      (∑ h : Fin n, e₁ h * D ^ (h : ℕ)) = (∑ h : Fin n, e₂ h * D ^ (h : ℕ)) →
      e₁ = e₂
  | 0, _, _, _, _, _, _ => funext fun h => Fin.elim0 h
  | n + 1, D, e₁, e₂, he₁, he₂, hsum => by
    have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (he₁ 0)
    have hsplit : ∀ e : Fin (n + 1) → ℕ,
        (∑ h : Fin (n + 1), e h * D ^ (h : ℕ)) =
          e 0 + D * ∑ i : Fin n, e i.succ * D ^ (i : ℕ) := by
      intro e
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', ← mul_assoc, mul_comm (e i.succ) D, mul_assoc]
    rw [hsplit e₁, hsplit e₂] at hsum
    have h0 : e₁ 0 = e₂ 0 := by
      have hmod := congr_arg (fun m => m % D) hsum
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (he₁ 0), Nat.mod_eq_of_lt (he₂ 0)] at hmod
      exact hmod
    have htail : (∑ i : Fin n, e₁ i.succ * D ^ (i : ℕ)) =
        ∑ i : Fin n, e₂ i.succ * D ^ (i : ℕ) := by
      have hmul : D * ∑ i : Fin n, e₁ i.succ * D ^ (i : ℕ) =
          D * ∑ i : Fin n, e₂ i.succ * D ^ (i : ℕ) := by
        have := hsum
        rw [h0] at this
        exact Nat.add_left_cancel this
      exact Nat.mul_left_cancel hD hmul
    have hih := baseD_sum_inj (fun i => he₁ i.succ) (fun i => he₂ i.succ) htail
    funext h
    refine Fin.cases h0 (fun i => congr_fun hih i) h

theorem kroneckerExp_inj {n D : ℕ} {a b : Fin n →₀ ℕ}
    (ha : ∀ h : Fin n, a h < D) (hb : ∀ h : Fin n, b h < D)
    (heq : kroneckerExp n D a = kroneckerExp n D b) : a = b :=
  Finsupp.ext (congr_fun (baseD_sum_inj ha hb heq))

theorem kroneckerHom_monomial {K : Type*} [CommSemiring K] (n D : ℕ)
    (a : Fin n →₀ ℕ) (c : K) :
    kroneckerHom K n D (MvPolynomial.monomial a c) =
      Polynomial.monomial (kroneckerExp n D a) c := by
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : kroneckerHom K n D (MvPolynomial.C c) = Polynomial.C c := by
    simp [kroneckerHom]
  have hprod :
      kroneckerHom K n D (a.prod fun x e => MvPolynomial.X x ^ e) =
        (Polynomial.X : K[X]) ^ kroneckerExp n D a := by
    rw [Finsupp.prod, map_prod]
    have hterm : ∀ x ∈ a.support,
        kroneckerHom K n D (MvPolynomial.X x ^ a x) =
          (Polynomial.X : K[X]) ^ (a x * D ^ (x : ℕ)) := by
      intro x _
      rw [map_pow, kroneckerHom, MvPolynomial.aeval_X, ← pow_mul, mul_comm (D ^ (x : ℕ)) (a x)]
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
    congr 1
    unfold kroneckerExp
    rw [← Finset.sum_subset (Finset.subset_univ a.support)]
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
  rw [hC, hprod, Polynomial.C_mul_X_pow_eq_monomial]

theorem coeff_kroneckerHom_of_degreeOf_lt {K : Type*} [CommSemiring K] {n D : ℕ}
    {P : MvPolynomial (Fin n) K} (hP : ∀ h : Fin n, P.degreeOf h < D)
    {a : Fin n →₀ ℕ} (ha : ∀ h : Fin n, a h < D) :
    (kroneckerHom K n D P).coeff (kroneckerExp n D a) = P.coeff a := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ b ∈ P.support,
      (kroneckerHom K n D (MvPolynomial.monomial b (P.coeff b))).coeff (kroneckerExp n D a) =
        if b = a then P.coeff a else 0 := by
    intro b hb
    rw [kroneckerHom_monomial, Polynomial.coeff_monomial]
    by_cases hba : b = a
    · subst hba
      simp
    · have hb_lt : ∀ h : Fin n, b h < D := fun h => by
        have hpos : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (ha h)
        exact (MvPolynomial.degreeOf_lt_iff hpos).mp (hP h) b hb
      have hne : kroneckerExp n D b ≠ kroneckerExp n D a := fun heq =>
        hba (kroneckerExp_inj hb_lt ha heq)
      simp [hne, hba]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm

theorem linearIndependent_kroneckerHom {K : Type*} [CommRing K] {n k D : ℕ}
    {f : Fin k → MvPolynomial (Fin n) K} (hli : LinearIndependent K f)
    (hD : ∀ v : Fin k, ∀ h : Fin n, (f v).degreeOf h < D) :
    LinearIndependent K (fun v : Fin k => kroneckerHom K n D (f v)) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc v₀
  let P : MvPolynomial (Fin n) K := ∑ v : Fin k, c v • f v
  have hKP : kroneckerHom K n D P = 0 := by
    dsimp [P]
    rw [map_sum]
    simpa only [AlgHom.map_smul_of_tower] using hc
  have hP_deg : ∀ h : Fin n, P.degreeOf h < D := by
    intro h
    have hpos : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hD v₀ h)
    rw [MvPolynomial.degreeOf_lt_iff hpos]
    intro a ha
    have ha_supp : ∃ v : Fin k, a ∈ (f v).support := by
      by_contra hnone
      push Not at hnone
      have hzero : P.coeff a = 0 := by
        dsimp [P]
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [MvPolynomial.coeff_smul, smul_eq_mul,
          MvPolynomial.notMem_support_iff.mp (hnone v), mul_zero]
      exact (MvPolynomial.mem_support_iff.mp ha) hzero
    rcases ha_supp with ⟨v, hv⟩
    exact (MvPolynomial.degreeOf_lt_iff hpos).mp (hD v h) a hv
  refine hli c ?_ v₀
  change P = 0
  ext a
  by_cases ha : a ∈ P.support
  · have ha_lt : ∀ h : Fin n, a h < D := fun h =>
      (MvPolynomial.degreeOf_lt_iff (lt_of_le_of_lt (Nat.zero_le _) (hD v₀ h))).mp (hP_deg h) a ha
    rw [← coeff_kroneckerHom_of_degreeOf_lt hP_deg ha_lt, hKP]
    simp
  · rw [MvPolynomial.notMem_support_iff.mp ha]
    simp

/- Section 3: Multivariable Chain Rule Under Kronecker Substitution -/

/-- Iterated partial derivative of `Q` along a list of variable indices. -/
def pderivWord {K : Type*} [CommSemiring K] {n : ℕ}
    (L : List (Fin n)) (Q : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  L.foldr (fun h R => MvPolynomial.pderiv h R) Q

theorem derivative_kroneckerHom {K : Type*} [CommRing K] (n D : ℕ)
    (Q : MvPolynomial (Fin n) K) :
    Polynomial.derivative (kroneckerHom K n D Q) =
      ∑ h : Fin n, Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ))) *
        kroneckerHom K n D (MvPolynomial.pderiv h Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    simp
  | add P R hP hR =>
    simp only [map_add, hP, hR, mul_add, Finset.sum_add_distrib]
  | mul_X P j hP =>
    have hX : kroneckerHom K n D (MvPolynomial.X j) = (Polynomial.X : K[X]) ^ (D ^ (j : ℕ)) := by
      simp [kroneckerHom]
    rw [map_mul, Polynomial.derivative_mul, hP, hX]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add,
      map_mul, hX, mul_add, Finset.sum_add_distrib]
    have hsum1 :
        (∑ h : Fin n,
          Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ))) *
            (kroneckerHom K n D (MvPolynomial.pderiv h P) *
              (Polynomial.X : K[X]) ^ (D ^ (j : ℕ)))) =
          (∑ h : Fin n,
            Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ))) *
              kroneckerHom K n D (MvPolynomial.pderiv h P)) *
            (Polynomial.X : K[X]) ^ (D ^ (j : ℕ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    have hsum2 :
        (∑ h : Fin n,
          Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ))) *
            (kroneckerHom K n D P *
              kroneckerHom K n D (if j = h then (1 : MvPolynomial (Fin n) K) else 0))) =
          kroneckerHom K n D P *
            Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (j : ℕ))) := by
      have hterm : ∀ h : Fin n,
          Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ))) *
            (kroneckerHom K n D P *
              kroneckerHom K n D (if j = h then (1 : MvPolynomial (Fin n) K) else 0)) =
            if j = h then
              kroneckerHom K n D P * Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (j : ℕ)))
            else 0 := by
        intro h
        by_cases hjh : j = h
        · subst hjh
          simp [mul_comm]
        · simp [hjh]
      rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_ite_eq]
      simp
    rw [hsum1, hsum2]

theorem exists_iterate_derivative_kroneckerHom_expansion {K : Type*} [CommRing K]
    (n D u : ℕ) :
    ∃ (S : Finset (List (Fin n))) (c : List (Fin n) → K[X]),
      (∀ L ∈ S, L.length ≤ u) ∧
      ∀ Q : MvPolynomial (Fin n) K,
        Polynomial.derivative^[u] (kroneckerHom K n D Q) =
          ∑ L ∈ S, c L * kroneckerHom K n D (pderivWord L Q) := by
  induction u with
  | zero =>
    refine ⟨{[]}, fun _ => 1, fun L hL => ?_, fun Q => ?_⟩
    · simp only [Finset.mem_singleton] at hL
      subst hL
      simp
    · simp [pderivWord]
  | succ u ih =>
    rcases ih with ⟨S, c, hlen, hQ⟩
    let S' : Finset (List (Fin n)) :=
      S ∪ Finset.univ.biUnion (fun h : Fin n => S.image (List.cons h))
    let c' : List (Fin n) → K[X] := fun M =>
      (if M ∈ S then Polynomial.derivative (c M) else 0) +
        ∑ h : Fin n, ∑ L ∈ S,
          if h :: L = M then
            c L * Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ)))
          else 0
    refine ⟨S', c', ?_, ?_⟩
    · intro M hM
      rw [Finset.mem_union] at hM
      rcases hM with hM | hM
      · exact Nat.le_succ_of_le (hlen M hM)
      · rw [Finset.mem_biUnion] at hM
        rcases hM with ⟨h, _, hM⟩
        rw [Finset.mem_image] at hM
        rcases hM with ⟨L, hL, rfl⟩
        simpa using Nat.succ_le_succ (hlen L hL)
    · intro Q
      rw [Function.iterate_succ_apply', hQ Q, map_sum]
      have hderiv :
          (∑ L ∈ S, Polynomial.derivative (c L * kroneckerHom K n D (pderivWord L Q))) =
            (∑ L ∈ S, Polynomial.derivative (c L) * kroneckerHom K n D (pderivWord L Q)) +
              ∑ h : Fin n, ∑ L ∈ S,
                (c L * Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ)))) *
                  kroneckerHom K n D (pderivWord (h :: L) Q) := by
        have hstep : ∀ L ∈ S,
            Polynomial.derivative (c L * kroneckerHom K n D (pderivWord L Q)) =
              Polynomial.derivative (c L) * kroneckerHom K n D (pderivWord L Q) +
                ∑ h : Fin n,
                  (c L * Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ)))) *
                    kroneckerHom K n D (pderivWord (h :: L) Q) := by
          intro L _
          rw [Polynomial.derivative_mul, derivative_kroneckerHom, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun h _ => ?_
          change c L * (Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ))) *
              kroneckerHom K n D (pderivWord (h :: L) Q)) =
            (c L * Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ)))) *
              kroneckerHom K n D (pderivWord (h :: L) Q)
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_comm]
      rw [hderiv]
      have hrhs :
          (∑ M ∈ S', c' M * kroneckerHom K n D (pderivWord M Q)) =
            (∑ M ∈ S',
              (if M ∈ S then Polynomial.derivative (c M) else 0) *
                kroneckerHom K n D (pderivWord M Q)) +
              ∑ M ∈ S',
                (∑ h : Fin n, ∑ L ∈ S,
                  if h :: L = M then
                    c L * Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ)))
                  else 0) * kroneckerHom K n D (pderivWord M Q) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun M _ => ?_
        dsimp [c']
        rw [add_mul]
      rw [hrhs]
      have hfirst :
          (∑ M ∈ S, Polynomial.derivative (c M) * kroneckerHom K n D (pderivWord M Q)) =
            ∑ M ∈ S',
              (if M ∈ S then Polynomial.derivative (c M) else 0) *
                kroneckerHom K n D (pderivWord M Q) := by
        have hsub :
            (∑ M ∈ S,
              (if M ∈ S then Polynomial.derivative (c M) else 0) *
                kroneckerHom K n D (pderivWord M Q)) =
              ∑ M ∈ S',
                (if M ∈ S then Polynomial.derivative (c M) else 0) *
                  kroneckerHom K n D (pderivWord M Q) :=
          Finset.sum_subset Finset.subset_union_left fun M _ hM => by simp [hM]
        rw [← hsub]
        refine Finset.sum_congr rfl fun M hM => ?_
        simp [hM]
      rw [hfirst]
      congr 1
      simp_rw [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L hL => ?_
      have hmem : h :: L ∈ S' := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ h, Finset.mem_image_of_mem _ hL⟩)
      have hterm : ∀ M ∈ S',
          (if h :: L = M then
            c L * Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ)))
          else 0) * kroneckerHom K n D (pderivWord M Q) =
            if M = h :: L then
              (c L * Polynomial.derivative ((Polynomial.X : K[X]) ^ (D ^ (h : ℕ)))) *
                kroneckerHom K n D (pderivWord (h :: L) Q)
            else 0 := by
        intro M _
        by_cases hML : M = h :: L
        · subst hML
          simp
        · have hLM : h :: L ≠ M := Ne.symm hML
          simp [hML, hLM]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hmem]

/- Section 4: Generalized Wronskian in `n` Variables -/

/-- For linearly independent polynomials `f : Fin k → MvPolynomial (Fin n) K`
over a field of characteristic zero, some choice of iterated partial derivatives
of order at most `u` in row `u` yields a nonzero generalized Wronskian determinant. -/
theorem exists_generalized_wronskian_ne_zero {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (f : Fin k → MvPolynomial (Fin n) K) (hli : LinearIndependent K f) :
    ∃ w : Fin k → List (Fin n),
      (∀ u : Fin k, (w u).length ≤ (u : ℕ)) ∧
      Matrix.det (Matrix.of fun u v : Fin k =>
        (w u).foldr (fun h Q => MvPolynomial.pderiv h Q) (f v)) ≠ 0 := by
  classical
  let D : ℕ := 1 + Finset.sup Finset.univ
    (fun v : Fin k => Finset.sup Finset.univ (fun h : Fin n => (f v).degreeOf h))
  have hD : ∀ v : Fin k, ∀ h : Fin n, (f v).degreeOf h < D := by
    intro v h
    have h1 : (f v).degreeOf h ≤
        Finset.sup Finset.univ (fun h' : Fin n => (f v).degreeOf h') :=
      Finset.le_sup (f := fun h' : Fin n => (f v).degreeOf h') (Finset.mem_univ h)
    have h2 : Finset.sup Finset.univ (fun h' : Fin n => (f v).degreeOf h') ≤
        Finset.sup Finset.univ
          (fun v' : Fin k => Finset.sup Finset.univ (fun h' : Fin n => (f v').degreeOf h')) :=
      Finset.le_sup
        (f := fun v' : Fin k => Finset.sup Finset.univ (fun h' : Fin n => (f v').degreeOf h'))
        (Finset.mem_univ v)
    dsimp [D]
    omega
  have hwr :
      Matrix.det (Matrix.of fun u v : Fin k =>
        Polynomial.derivative^[u.val] (kroneckerHom K n D (f v))) ≠ 0 :=
    ordinaryWronskian_ne_zero (linearIndependent_kroneckerHom hli hD)
  choose A c hlen hexp using
    fun u : Fin k => exists_iterate_derivative_kroneckerHom_expansion (K := K) n D u.val
  let g : (u : Fin k) → List (Fin n) → (Fin k → K[X]) :=
    fun u L v => c u L * kroneckerHom K n D (pderivWord L (f v))
  have hdet_eq :
      Matrix.det (Matrix.of fun u v : Fin k =>
        Polynomial.derivative^[u.val] (kroneckerHom K n D (f v))) =
        ∑ w ∈ Fintype.piFinset A, Matrix.det (Matrix.of fun u v : Fin k => g u (w u) v) := by
    have hmat :
        (Matrix.of fun u v : Fin k =>
          Polynomial.derivative^[u.val] (kroneckerHom K n D (f v))) =
          fun u => ∑ L ∈ A u, g u L := by
      refine Matrix.ext fun u v => ?_
      simp only [Matrix.of_apply, Finset.sum_apply, g]
      exact hexp u (f v)
    change Matrix.detRowAlternating
      (Matrix.of fun u v : Fin k =>
        Polynomial.derivative^[u.val] (kroneckerHom K n D (f v))) = _
    rw [hmat]
    exact MultilinearMap.map_sum_finset Matrix.detRowAlternating.toMultilinearMap g A
  rw [hdet_eq] at hwr
  obtain ⟨w, hw_mem, hw_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwr
  refine ⟨w, fun u => hlen u (w u) (Fintype.mem_piFinset.mp hw_mem u), ?_⟩
  have hfactor :
      Matrix.det (Matrix.of fun u v : Fin k => g u (w u) v) =
        (∏ u : Fin k, c u (w u)) *
          kroneckerHom K n D (Matrix.det (Matrix.of fun u v : Fin k => pderivWord (w u) (f v))) := by
    let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) K) :=
      Matrix.of fun u v : Fin k => pderivWord (w u) (f v)
    have hmat :
        (Matrix.of fun u v : Fin k => g u (w u) v) =
          Matrix.of fun u v : Fin k => c u (w u) * ((kroneckerHom K n D).mapMatrix M) u v := by
      ext u v : 2
      rfl
    rw [hmat, Matrix.det_mul_column, AlgHom.map_det]
  rw [hfactor] at hw_ne
  intro hdet0
  change Matrix.det (Matrix.of fun u v : Fin k => pderivWord (w u) (f v)) = 0 at hdet0
  apply hw_ne
  rw [hdet0, map_zero, mul_zero]

/- Section 5: Characteristic-Two Counterexample Control -/

/-- In characteristic two, `1` and `X 0 ^ 2` are linearly independent over `ZMod 2`,
yet every admissible generalized Wronskian matrix has determinant zero. -/
theorem o3_generalized_wronskian_fails_char_two :
    ∃ f : Fin 2 → MvPolynomial (Fin 1) (ZMod 2),
      LinearIndependent (ZMod 2) f ∧
      ∀ w : Fin 2 → List (Fin 1),
        Matrix.det (Matrix.of fun u v : Fin 2 =>
          (w u).foldr (fun h Q => MvPolynomial.pderiv h Q) (f v)) = 0 ∨
        ∃ u : Fin 2, (u : ℕ) < (w u).length := by
  let f : Fin 2 → MvPolynomial (Fin 1) (ZMod 2) := ![1, MvPolynomial.X 0 ^ 2]
  refine ⟨f, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hsum i
    rw [Fin.sum_univ_two] at hsum
    have h0 : g 0 = 0 := by
      have hc := congr_arg (fun P : MvPolynomial (Fin 1) (ZMod 2) => P.coeff 0) hsum
      have hx2 : (MvPolynomial.X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).coeff 0 = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin 1) 2 ≠ 0 := by
          intro h
          have := congr_arg (fun a : Fin 1 →₀ ℕ => a 0) h
          simp at this
        simp [hne]
      simpa [f, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_smul, hx2] using hc
    have h1 : g 1 = 0 := by
      have hc := congr_arg
        (fun P : MvPolynomial (Fin 1) (ZMod 2) => P.coeff (Finsupp.single 0 2)) hsum
      have hx0 : (1 : MvPolynomial (Fin 1) (ZMod 2)).coeff (Finsupp.single 0 2) = 0 := by
        rw [MvPolynomial.coeff_one]
        have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := by
          intro h
          have := congr_arg (fun a : Fin 1 →₀ ℕ => a 0) h
          simp at this
        simp [hne]
      have hx2 : (MvPolynomial.X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).coeff
          (Finsupp.single 0 2) = 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        simp
      simpa [f, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_smul, hx0, hx2] using hc
    fin_cases i
    · exact h0
    · exact h1
  · intro w
    by_cases hlen : ∃ u : Fin 2, (u : ℕ) < (w u).length
    · exact Or.inr hlen
    · left
      push Not at hlen
      have hw0 : w 0 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hlen 0))
      have hp0 : MvPolynomial.pderiv (0 : Fin 1) (f 0) = 0 := by
        simp [f]
      have hp1 : MvPolynomial.pderiv (0 : Fin 1) (f 1) = 0 := by
        have hsq : (MvPolynomial.X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) =
            MvPolynomial.X 0 * MvPolynomial.X 0 := sq _
        dsimp [f]
        rw [hsq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, mul_one]
        calc
          MvPolynomial.X (0 : Fin 1) + MvPolynomial.X 0
              = (1 + 1 : MvPolynomial (Fin 1) (ZMod 2)) * MvPolynomial.X 0 := by ring
          _ = MvPolynomial.C (1 + 1 : ZMod 2) * MvPolynomial.X 0 := by
            rw [map_add, MvPolynomial.C_1]
          _ = 0 := by
            rw [show (1 + 1 : ZMod 2) = 0 by decide, map_zero, zero_mul]
      cases hw1 : w 1 with
      | nil =>
        refine Matrix.det_zero_of_row_eq (by decide : (0 : Fin 2) ≠ 1) ?_
        ext v
        simp [hw0, hw1]
      | cons h tl =>
        have htl : tl = [] := by
          have hle := hlen 1
          rw [hw1, List.length_cons] at hle
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hh : h = 0 := Fin.eq_zero h
        subst htl hh
        refine Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 2) ?_
        intro v
        fin_cases v <;> simp [hw1, hp0, hp1]

end

end PiTower.Staging.W17B2GeneralizedWronskian
