import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import PiTower.Verified.RamanujanDifferentialRing

/-!
# Ramanujan system: cusp equilibrium, Euler operator and formal `q`-series
(`PiTower.Verified.EisensteinQSeries`)

Extends `PiTower.Verified.RamanujanDifferentialRing` (the derivation `D = ramanujanDeriv` on
`ℚ[P, Q, R]` with `D P = (P² - Q)/12`, `D Q = (PQ - R)/3`, `D R = (PR - Q²)/2`).

Main results:
- `intertwine`: an algebra map out of `ℚ[P, Q, R]` that intertwines `D` with a derivation on the
  generators intertwines them everywhere.
- `cuspEval_ramanujanDeriv`: evaluation at `(1, 1, 1)` kills `D F` for every `F`.
- `ramanujanDeriv_isWeightedHomogeneous`: for weights `(2, 4, 6)`, `D` maps weight `n` to
  weight `n + 2`.
- `delta_irreducible`, `delta_prime`, `delta_ideal_prime_differential`: `Δ = Q³ - R²` is prime and
  `Ideal.span {Δ}` is a prime `D`-stable ideal containing no power of `P`.
- `qDeriv`, `coeff_qDeriv`: the Euler operator `θ = q d/dq` on `ℚ⟦q⟧`.
- `seriesHom_intertwine`: for a formal solution `(p, q, r)` of the Ramanujan system,
  `(P, Q, R) ↦ (p, q, r)` is a differential homomorphism `(ℚ[P, Q, R], D) → (ℚ⟦q⟧, θ)`.
- `low_order_coeffs`: constant terms `(1, 1, 1)` and `p₁ = -24` force `q₁ = 240`, `r₁ = -504`
  and `q³ - r² = 1728 q + O(q²)`.
- `existsUnique_ramanujan_solution`: exactly one formal solution has constant terms `(1, 1, 1)`
  and `p₁ = -24` (order-`n` determinant `72 n² (n - 1)`).
- `eisCoeff_divisor_sums`: its coefficients of order `1, 2, 3` equal `-24 σ₁`, `240 σ₃`,
  `-504 σ₅`. Agreement at all orders (Ramanujan's identities) is not proved here.
-/

namespace PiTower.EisensteinQSeries

open PiTower.RamanujanDifferentialRing

/-! ## 1. Intertwining principle for algebra maps out of `ℚ[P, Q, R]` -/

/-- If an algebra map `φ : ℚ[P, Q, R] → B` intertwines `ramanujanDeriv` with a derivation `θ`
of `B` on the three generators, then it intertwines them on every polynomial. -/
theorem intertwine {B : Type*} [CommRing B] [Algebra ℚ B]
    (φ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] B) (θ : Derivation ℚ B B)
    (h : ∀ i, θ (φ (MvPolynomial.X i)) = φ (ramanujanDeriv (MvPolynomial.X i)))
    (F : MvPolynomial (Fin 3) ℚ) : θ (φ F) = φ (ramanujanDeriv F) := by
  induction F using MvPolynomial.induction_on
  next a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap,
      Derivation.map_algebraMap, map_zero]
  next p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, map_add]
  next p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, h]

/-! ## 2. The cusp `(P, Q, R) ↦ (1, 1, 1)` is a differential equilibrium -/

/-- Evaluation at the cusp value `(E₂, E₄, E₆)(q = 0) = (1, 1, 1)`. -/
noncomputable def cuspEval : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval (fun _ => (1 : ℚ))

theorem cuspEval_ramanujanDeriv_X (i : Fin 3) :
    cuspEval (ramanujanDeriv (MvPolynomial.X i)) = 0 := by
  fin_cases i
  · show cuspEval (ramanujanDeriv P) = 0
    rw [ramanujanDeriv_P]; simp [cuspEval, P, Q]
  · show cuspEval (ramanujanDeriv Q) = 0
    rw [ramanujanDeriv_Q]; simp [cuspEval, P, Q, R]
  · show cuspEval (ramanujanDeriv R) = 0
    rw [ramanujanDeriv_R]; simp [cuspEval, P, Q, R]

/-- **Cusp equilibrium:** `cuspEval (D F) = 0` for every `F ∈ ℚ[P, Q, R]`. -/
theorem cuspEval_ramanujanDeriv (F : MvPolynomial (Fin 3) ℚ) :
    cuspEval (ramanujanDeriv F) = 0 := by
  have h := intertwine cuspEval (0 : Derivation ℚ ℚ ℚ)
    (fun i => by rw [cuspEval_ramanujanDeriv_X, zero_apply]) F
  rw [← h, zero_apply]

/-- No power of `P` lies in `Ideal.span {Δ}` (`P` is not nilpotent modulo `Δ`). -/
theorem P_pow_notMem_delta_ideal (n : ℕ) :
    P ^ n ∉ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) := by
  intro h
  have hev := eval_ones_eq_zero_of_mem_delta_ideal h
  simp [P] at hev

/-! ## 3. The Euler operator `θ = q d/dq` on `ℚ⟦q⟧` -/

/-- The Euler operator `θ = q · d/dq` as a `ℚ`-derivation of `ℚ⟦q⟧`. -/
noncomputable def qDeriv : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) :=
  (PowerSeries.X : PowerSeries ℚ) • PowerSeries.derivative (R := ℚ)

theorem qDeriv_apply (f : PowerSeries ℚ) :
    qDeriv f = PowerSeries.X * PowerSeries.derivative (R := ℚ) f := by
  simp [qDeriv]

/-- `θ` acts diagonally on coefficients: `coeff n (θ f) = n * coeff n f`. -/
theorem coeff_qDeriv (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (qDeriv f) = (n : ℚ) * PowerSeries.coeff n f := by
  rw [qDeriv_apply]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

/-! ## 4. Formal solutions of the Ramanujan system -/

/-- `(p, q, r)` solves Ramanujan's system for `θ = q d/dq`. -/
def IsRamanujanSolution (p q r : PowerSeries ℚ) : Prop :=
  qDeriv p = ((1 : ℚ) / 12) • (p ^ (2 : ℕ) - q) ∧
  qDeriv q = ((1 : ℚ) / 3) • (p * q - r) ∧
  qDeriv r = ((1 : ℚ) / 2) • (p * r - q ^ (2 : ℕ))

/-- The evaluation homomorphism `ℚ[P, Q, R] → ℚ⟦q⟧`, `(P, Q, R) ↦ (p, q, r)`. -/
noncomputable def seriesHom (p q r : PowerSeries ℚ) :
    MvPolynomial (Fin 3) ℚ →ₐ[ℚ] PowerSeries ℚ :=
  MvPolynomial.aeval ![p, q, r]

/-- **Differential homomorphism:** for a solution `(p, q, r)`, evaluation intertwines
`ramanujanDeriv` with `θ`. -/
theorem seriesHom_intertwine {p q r : PowerSeries ℚ} (h : IsRamanujanSolution p q r)
    (F : MvPolynomial (Fin 3) ℚ) :
    qDeriv (seriesHom p q r F) = seriesHom p q r (ramanujanDeriv F) := by
  refine intertwine _ _ (fun i => ?_) F
  fin_cases i
  · show qDeriv (seriesHom p q r P) = seriesHom p q r (ramanujanDeriv P)
    rw [ramanujanDeriv_P]; simpa [seriesHom, P, Q] using h.1
  · show qDeriv (seriesHom p q r Q) = seriesHom p q r (ramanujanDeriv Q)
    rw [ramanujanDeriv_Q]; simpa [seriesHom, P, Q, R] using h.2.1
  · show qDeriv (seriesHom p q r R) = seriesHom p q r (ramanujanDeriv R)
    rw [ramanujanDeriv_R]; simpa [seriesHom, P, Q, R] using h.2.2

theorem seriesHom_delta (p q r : PowerSeries ℚ) :
    seriesHom p q r Δ = q ^ (3 : ℕ) - r ^ (2 : ℕ) := by
  simp [seriesHom, Δ, Q, R]

/-- The discriminant series `Δ(q) = q³ - r²` satisfies `θ Δ = p Δ`. -/
theorem qDeriv_delta_series {p q r : PowerSeries ℚ} (h : IsRamanujanSolution p q r) :
    qDeriv (q ^ (3 : ℕ) - r ^ (2 : ℕ)) = p * (q ^ (3 : ℕ) - r ^ (2 : ℕ)) := by
  rw [← seriesHom_delta, seriesHom_intertwine h, ramanujanDeriv_delta, map_mul, seriesHom_delta]
  simp [seriesHom, P]

/-! ## 5. Low-order coefficients forced by the system -/

theorem coeff_zero_mul' (f g : PowerSeries ℚ) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  simp [PowerSeries.coeff_mul]

theorem coeff_one_mul' (f g : PowerSeries ℚ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

/-- **Eisenstein normalisation from the ODE alone.** Any formal solution with constant terms
`(1, 1, 1)` and `coeff 1 p = -24` has `coeff 1 q = 240`, `coeff 1 r = -504`, and discriminant
series `q³ - r² = 1728 q + O(q²)`. -/
theorem low_order_coeffs {p q r : PowerSeries ℚ} (h : IsRamanujanSolution p q r)
    (hp0 : PowerSeries.coeff 0 p = 1) (hq0 : PowerSeries.coeff 0 q = 1)
    (hr0 : PowerSeries.coeff 0 r = 1) (hp1 : PowerSeries.coeff 1 p = -24) :
    PowerSeries.coeff 1 q = 240 ∧ PowerSeries.coeff 1 r = -504 ∧
      PowerSeries.coeff 0 (q ^ (3 : ℕ) - r ^ (2 : ℕ)) = 0 ∧
      PowerSeries.coeff 1 (q ^ (3 : ℕ) - r ^ (2 : ℕ)) = 1728 := by
  have e1 := congrArg (PowerSeries.coeff 1) h.1
  have e2 := congrArg (PowerSeries.coeff 1) h.2.1
  simp only [coeff_qDeriv, map_smul, map_sub, pow_two, coeff_one_mul', smul_eq_mul, hp0, hq0,
    hp1] at e1 e2
  push_cast at e1 e2
  have hq1 : PowerSeries.coeff 1 q = 240 := by linarith
  have hr1 : PowerSeries.coeff 1 r = -504 := by rw [hq1] at e2; linarith
  refine ⟨hq1, hr1, ?_, ?_⟩
  · simp only [map_sub, pow_succ, pow_zero, one_mul, coeff_zero_mul', hq0, hr0]; norm_num
  · simp only [map_sub, pow_succ, pow_zero, one_mul, coeff_one_mul', coeff_zero_mul', hq0, hr0,
      hq1, hr1]
    norm_num

/-- Consequently the discriminant series of such a solution is nonzero. -/
theorem delta_series_ne_zero {p q r : PowerSeries ℚ} (h : IsRamanujanSolution p q r)
    (hp0 : PowerSeries.coeff 0 p = 1) (hq0 : PowerSeries.coeff 0 q = 1)
    (hr0 : PowerSeries.coeff 0 r = 1) (hp1 : PowerSeries.coeff 1 p = -24) :
    q ^ (3 : ℕ) - r ^ (2 : ℕ) ≠ 0 := by
  intro h0
  have := (low_order_coeffs h hp0 hq0 hr0 hp1).2.2.2
  rw [h0, map_zero] at this
  norm_num at this

/-! ## 6. Weight grading: `ramanujanDeriv` raises modular weight by exactly `2` -/

/-- Modular weights `(2, 4, 6)` of the generators `(P, Q, R)`. -/
def wt : Fin 3 → ℕ := ![2, 4, 6]

/-- Weighted homogeneity for the modular weights `(2, 4, 6)`. -/
abbrev WH (F : MvPolynomial (Fin 3) ℚ) (n : ℕ) : Prop :=
  MvPolynomial.IsWeightedHomogeneous wt F n

theorem WH.add' {F G : MvPolynomial (Fin 3) ℚ} {n : ℕ} (hF : WH F n) (hG : WH G n) :
    WH (F + G) n :=
  (MvPolynomial.mem_weightedHomogeneousSubmodule ℚ wt n _).mp
    (Submodule.add_mem _ ((MvPolynomial.mem_weightedHomogeneousSubmodule ℚ wt n _).mpr hF)
      ((MvPolynomial.mem_weightedHomogeneousSubmodule ℚ wt n _).mpr hG))

theorem WH.sub' {F G : MvPolynomial (Fin 3) ℚ} {n : ℕ} (hF : WH F n) (hG : WH G n) :
    WH (F - G) n :=
  (MvPolynomial.mem_weightedHomogeneousSubmodule ℚ wt n _).mp
    (Submodule.sub_mem _ ((MvPolynomial.mem_weightedHomogeneousSubmodule ℚ wt n _).mpr hF)
      ((MvPolynomial.mem_weightedHomogeneousSubmodule ℚ wt n _).mpr hG))

theorem WH.smul' {F : MvPolynomial (Fin 3) ℚ} {n : ℕ} (c : ℚ) (hF : WH F n) :
    WH (c • F) n :=
  (MvPolynomial.mem_weightedHomogeneousSubmodule ℚ wt n _).mp
    (Submodule.smul_mem _ c ((MvPolynomial.mem_weightedHomogeneousSubmodule ℚ wt n _).mpr hF))

theorem WH.mul' {F G : MvPolynomial (Fin 3) ℚ} {a b c : ℕ} (hF : WH F a) (hG : WH G b)
    (hc : a + b = c) : WH (F * G) c := hc ▸ hF.mul hG

theorem WH_zero (n : ℕ) : WH 0 n := MvPolynomial.isWeightedHomogeneous_zero ℚ wt n

theorem WH_P : WH P 2 := MvPolynomial.isWeightedHomogeneous_X ℚ wt 0
theorem WH_Q : WH Q 4 := MvPolynomial.isWeightedHomogeneous_X ℚ wt 1
theorem WH_R : WH R 6 := MvPolynomial.isWeightedHomogeneous_X ℚ wt 2

/-- `Δ = Q³ - R²` has modular weight `12`. -/
theorem WH_delta : WH Δ 12 :=
  WH.sub' (by simpa using WH_Q.pow 3) (by simpa using WH_R.pow 2)

/-- `F` has some weight `a` and `D F` has weight `a + 2`. -/
def ShiftsByTwo (F : MvPolynomial (Fin 3) ℚ) : Prop :=
  ∃ a : ℕ, WH F a ∧ WH (ramanujanDeriv F) (a + 2)

theorem shiftsByTwo_X (i : Fin 3) : ShiftsByTwo (MvPolynomial.X i) := by
  fin_cases i
  · refine ⟨2, WH_P, ?_⟩
    show WH (ramanujanDeriv P) 4
    rw [ramanujanDeriv_P]
    exact WH.smul' _ (WH.sub' (by simpa using WH_P.pow 2) WH_Q)
  · refine ⟨4, WH_Q, ?_⟩
    show WH (ramanujanDeriv Q) 6
    rw [ramanujanDeriv_Q]
    exact WH.smul' _ (WH.sub' (WH.mul' WH_P WH_Q rfl) WH_R)
  · refine ⟨6, WH_R, ?_⟩
    show WH (ramanujanDeriv R) 8
    rw [ramanujanDeriv_R]
    exact WH.smul' _ (WH.sub' (WH.mul' WH_P WH_R rfl) (by simpa using WH_Q.pow 2))

theorem shiftsByTwo_C (c : ℚ) : ShiftsByTwo (MvPolynomial.C c) := by
  refine ⟨0, MvPolynomial.isWeightedHomogeneous_C wt c, ?_⟩
  rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
  exact WH_zero _

theorem ShiftsByTwo.mul {F G : MvPolynomial (Fin 3) ℚ} (hF : ShiftsByTwo F)
    (hG : ShiftsByTwo G) : ShiftsByTwo (F * G) := by
  obtain ⟨a, ha, hDa⟩ := hF
  obtain ⟨b, hb, hDb⟩ := hG
  refine ⟨a + b, ha.mul hb, ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact WH.add' (WH.mul' ha hDb (by omega)) (WH.mul' hb hDa (by omega))

theorem ShiftsByTwo.pow {F : MvPolynomial (Fin 3) ℚ} (hF : ShiftsByTwo F) (k : ℕ) :
    ShiftsByTwo (F ^ k) := by
  induction k with
  | zero => simpa using shiftsByTwo_C 1
  | succ k ih => rw [pow_succ]; exact ih.mul hF

theorem shiftsByTwo_monomial (d : Fin 3 →₀ ℕ) (c : ℚ) :
    ShiftsByTwo (MvPolynomial.monomial d c) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  exact (shiftsByTwo_C c).mul
    ((((shiftsByTwo_X 0).pow _).mul ((shiftsByTwo_X 1).pow _)).mul ((shiftsByTwo_X 2).pow _))

/-- **Weight shift:** `ramanujanDeriv` maps weight-`n` homogeneous polynomials (weights
`(2, 4, 6)`) to weight-`(n + 2)` homogeneous polynomials. -/
theorem ramanujanDeriv_isWeightedHomogeneous {F : MvPolynomial (Fin 3) ℚ} {n : ℕ}
    (hF : WH F n) : WH (ramanujanDeriv F) (n + 2) := by
  classical
  rw [MvPolynomial.as_sum F, map_sum]
  refine (MvPolynomial.mem_weightedHomogeneousSubmodule ℚ wt (n + 2) _).mp
    (Submodule.sum_mem _ (fun d hd => ?_))
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  have hc := MvPolynomial.mem_support_iff.mp hd
  obtain ⟨a, ha, hDa⟩ := shiftsByTwo_monomial d (F.coeff d)
  have hne : MvPolynomial.monomial d (F.coeff d) ≠ 0 := by
    simpa using hc
  have han : a = n :=
    ha.inj_right hne (MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (hF hc))
  exact han ▸ hDa

/-- `D Δ = P Δ` has weight `14`. -/
theorem WH_ramanujanDeriv_delta : WH (ramanujanDeriv Δ) 14 :=
  ramanujanDeriv_isWeightedHomogeneous WH_delta

/-! ## 7. `Δ = Q³ - R²` is prime, so `Ideal.span {Δ}` is a prime `D`-invariant ideal -/

/-- `Y³` (one variable, inside `ℚ[Y, Z]`) is not a square. -/
theorem not_sq_X_pow_three (g : MvPolynomial (Fin 2) ℚ) :
    g ^ (2 : ℕ) ≠ MvPolynomial.X 0 ^ (3 : ℕ) := by
  intro h
  have h' := congrArg (MvPolynomial.aeval (![Polynomial.X, 0] : Fin 2 → Polynomial ℚ)) h
  rw [map_pow, map_pow, MvPolynomial.aeval_X] at h'
  have hd := congrArg Polynomial.natDegree h'
  rw [Polynomial.natDegree_pow] at hd
  simp only [Matrix.cons_val_zero, Polynomial.natDegree_X_pow] at hd
  omega

/-- The monic quadratic `T² - C (Y³)` over `ℚ[Y, Z]` is irreducible. -/
theorem irreducible_X_sq_sub_C :
    Irreducible (Polynomial.X ^ (2 : ℕ) -
      Polynomial.C (MvPolynomial.X 0 ^ (3 : ℕ) : MvPolynomial (Fin 2) ℚ)) := by
  have hmon : (Polynomial.X ^ (2 : ℕ) -
      Polynomial.C (MvPolynomial.X 0 ^ (3 : ℕ) : MvPolynomial (Fin 2) ℚ)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hdeg : (Polynomial.X ^ (2 : ℕ) -
      Polynomial.C (MvPolynomial.X 0 ^ (3 : ℕ) : MvPolynomial (Fin 2) ℚ)).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C _
  rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Polynomial.roots_eq_zero_iff_not_isRoot hmon.ne_zero]
  intro g hg
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hg
  exact not_sq_X_pow_three g hg

/-- Image of `Δ` after swapping `P ↔ R` and singling out the new first variable. -/
theorem finSucc_rename_delta :
    MvPolynomial.finSuccEquiv ℚ 2
        (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 3) 2) Δ) =
      -(Polynomial.X ^ (2 : ℕ) -
        Polynomial.C (MvPolynomial.X 0 ^ (3 : ℕ) : MvPolynomial (Fin 2) ℚ)) := by
  have h1 : MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X 1) =
      Polynomial.C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  simp only [Δ, Q, R, map_sub, map_pow, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    hs1, hs2, h1, MvPolynomial.finSuccEquiv_X_zero]
  ring

/-- **`Δ = Q³ - R²` is irreducible in `ℚ[P, Q, R]`.** -/
theorem delta_irreducible : Irreducible Δ := by
  rw [← MulEquiv.irreducible_iff (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 3) 2)),
    ← MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℚ 2), finSucc_rename_delta]
  have hu : IsUnit (-1 : Polynomial (MvPolynomial (Fin 2) ℚ)) := by
    have := Units.isUnit (-1 : (Polynomial (MvPolynomial (Fin 2) ℚ))ˣ)
    rwa [Units.val_neg, Units.val_one] at this
  have key := (irreducible_isUnit_mul hu).mpr irreducible_X_sq_sub_C
  convert key using 1
  ring

/-- **`Δ` is prime** (`ℚ[P, Q, R]` is a UFD). -/
theorem delta_prime : Prime Δ :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp delta_irreducible

/-- **`Ideal.span {Δ}` is a prime ideal.** -/
theorem delta_ideal_isPrime : (Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ))).IsPrime :=
  (Ideal.span_singleton_prime delta_ne_zero).mpr delta_prime

/-- **Prime `D`-invariant ideal:** `Ideal.span {Δ}` is prime, `D`-stable, and contains no power
of `P`. -/
theorem delta_ideal_prime_differential :
    (Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ))).IsPrime ∧
      (∀ f ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)),
        ramanujanDeriv f ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ))) ∧
      ∀ n : ℕ, P ^ n ∉ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) :=
  ⟨delta_ideal_isPrime, delta_ideal_invariant, P_pow_notMem_delta_ideal⟩

/-! ## 8. Coefficient recursion of the Ramanujan system -/

/-- Interior convolution `∑_{i + j = m} a (i + 1) * b (j + 1)`. -/
def inner (a b : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ x ∈ Finset.antidiagonal m, a (x.1 + 1) * b (x.2 + 1)

theorem coeff_mul_add_two (f g : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 2) (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff (m + 2) g +
        PowerSeries.coeff (m + 2) f * PowerSeries.coeff 0 g +
        inner (fun k => PowerSeries.coeff k f) (fun k => PowerSeries.coeff k g) m := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ', inner]
  ring

/-- Coefficient form of the system at order `m + 2`, for constant terms `(1, 1, 1)`. With
`n = m + 2` the unknowns `(a, b, c) = (pₙ, qₙ, rₙ)` satisfy the `3 × 3` linear system with matrix
`[[12n-2, 1, 0], [-1, 3n-1, 1], [-1, 2, 2n-1]]` whose right side involves only lower
coefficients. -/
theorem coeff_system {p q r : PowerSeries ℚ} (h : IsRamanujanSolution p q r)
    (hp0 : PowerSeries.coeff 0 p = 1) (hq0 : PowerSeries.coeff 0 q = 1)
    (hr0 : PowerSeries.coeff 0 r = 1) (m : ℕ) :
    let n : ℚ := (m : ℚ) + 2
    let a := PowerSeries.coeff (m + 2) p
    let b := PowerSeries.coeff (m + 2) q
    let c := PowerSeries.coeff (m + 2) r
    let A := inner (fun k => PowerSeries.coeff k p) (fun k => PowerSeries.coeff k p) m
    let B := inner (fun k => PowerSeries.coeff k p) (fun k => PowerSeries.coeff k q) m
    let C := inner (fun k => PowerSeries.coeff k p) (fun k => PowerSeries.coeff k r) m
    let D := inner (fun k => PowerSeries.coeff k q) (fun k => PowerSeries.coeff k q) m
    (12 * n - 2) * a + b = A ∧ -a + (3 * n - 1) * b + c = B ∧
      -a + 2 * b + (2 * n - 1) * c = C - D := by
  intro n a b c A B C D
  have e1 := congrArg (PowerSeries.coeff (m + 2)) h.1
  have e2 := congrArg (PowerSeries.coeff (m + 2)) h.2.1
  have e3 := congrArg (PowerSeries.coeff (m + 2)) h.2.2
  simp only [coeff_qDeriv, map_smul, map_sub, pow_two, coeff_mul_add_two, smul_eq_mul, hp0, hq0,
    hr0] at e1 e2 e3
  push_cast at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · linear_combination 12 * e1
  · linear_combination 3 * e2
  · linear_combination 2 * e3

/-! ## 9. Uniqueness of the normalised formal solution -/

/-- **Uniqueness:** a formal solution of the Ramanujan system is determined by the constant
terms `(1, 1, 1)` and `coeff 1 p`. (The order-`1` system is singular, which is why `coeff 1 p`
is free; for every order `n ≥ 2` the determinant `72 n² (n - 1)` is nonzero.) -/
theorem solution_unique {p q r p' q' r' : PowerSeries ℚ}
    (h : IsRamanujanSolution p q r) (h' : IsRamanujanSolution p' q' r')
    (hp0 : PowerSeries.coeff 0 p = 1) (hq0 : PowerSeries.coeff 0 q = 1)
    (hr0 : PowerSeries.coeff 0 r = 1)
    (hp0' : PowerSeries.coeff 0 p' = 1) (hq0' : PowerSeries.coeff 0 q' = 1)
    (hr0' : PowerSeries.coeff 0 r' = 1)
    (hp1 : PowerSeries.coeff 1 p = PowerSeries.coeff 1 p') :
    p = p' ∧ q = q' ∧ r = r' := by
  have key : ∀ n, PowerSeries.coeff n p = PowerSeries.coeff n p' ∧
      PowerSeries.coeff n q = PowerSeries.coeff n q' ∧
      PowerSeries.coeff n r = PowerSeries.coeff n r' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => exact ⟨hp0.trans hp0'.symm, hq0.trans hq0'.symm, hr0.trans hr0'.symm⟩
      | 1, _ =>
        have e1 := congrArg (PowerSeries.coeff 1) h.1
        have e2 := congrArg (PowerSeries.coeff 1) h.2.1
        have e1' := congrArg (PowerSeries.coeff 1) h'.1
        have e2' := congrArg (PowerSeries.coeff 1) h'.2.1
        simp only [coeff_qDeriv, map_smul, map_sub, pow_two, coeff_one_mul', smul_eq_mul, hp0,
          hq0, hp0', hq0'] at e1 e2 e1' e2'
        push_cast at e1 e2 e1' e2'
        have hq1 : PowerSeries.coeff 1 q = PowerSeries.coeff 1 q' := by
          rw [hp1] at e1; linarith
        refine ⟨hp1, hq1, ?_⟩
        rw [hp1, hq1] at e2; linarith
      | m + 2, ih =>
        have hA : ∀ x ∈ Finset.antidiagonal m, x.1 + 1 < m + 2 ∧ x.2 + 1 < m + 2 := by
          intro x hx; rw [Finset.mem_antidiagonal] at hx; omega
        have hinner : ∀ (f g f' g' : PowerSeries ℚ),
            (∀ k < m + 2, PowerSeries.coeff k f = PowerSeries.coeff k f') →
            (∀ k < m + 2, PowerSeries.coeff k g = PowerSeries.coeff k g') →
            inner (fun k => PowerSeries.coeff k f) (fun k => PowerSeries.coeff k g) m =
              inner (fun k => PowerSeries.coeff k f') (fun k => PowerSeries.coeff k g') m := by
          intro f g f' g' hf hg
          refine Finset.sum_congr rfl (fun x hx => ?_)
          beta_reduce
          rw [hf _ (hA x hx).1, hg _ (hA x hx).2]
        obtain ⟨s1, s2, s3⟩ := coeff_system h hp0 hq0 hr0 m
        obtain ⟨t1, t2, t3⟩ := coeff_system h' hp0' hq0' hr0' m
        have Ip := fun k hk => (ih k hk).1
        have Iq := fun k hk => (ih k hk).2.1
        have Ir := fun k hk => (ih k hk).2.2
        rw [hinner p p p' p' Ip Ip] at s1
        rw [hinner p q p' q' Ip Iq] at s2
        rw [hinner p r p' r' Ip Ir, hinner q q q' q' Iq Iq] at s3
        have hdet : (72 : ℚ) * ((m : ℚ) + 2) ^ 2 * ((m : ℚ) + 1) ≠ 0 := by positivity
        set n : ℚ := (m : ℚ) + 2 with hn
        set u := PowerSeries.coeff (m + 2) p - PowerSeries.coeff (m + 2) p'
        set v := PowerSeries.coeff (m + 2) q - PowerSeries.coeff (m + 2) q'
        set w := PowerSeries.coeff (m + 2) r - PowerSeries.coeff (m + 2) r'
        have hu : 72 * n ^ 2 * (n - 1) * u = 0 := by
          linear_combination (6 * n ^ 2 - 5 * n - 1) * (s1 - t1) + (1 - 2 * n) * (s2 - t2) +
            (s3 - t3)
        have hv : 72 * n ^ 2 * (n - 1) * v = 0 := by
          linear_combination (2 * n - 2) * (s1 - t1) + (24 * n ^ 2 - 16 * n + 2) * (s2 - t2) +
            (2 - 12 * n) * (s3 - t3)
        have hw : 72 * n ^ 2 * (n - 1) * w = 0 := by
          linear_combination (3 * n - 3) * (s1 - t1) + (3 - 24 * n) * (s2 - t2) +
            (36 * n ^ 2 - 18 * n + 3) * (s3 - t3)
        have hd : 72 * n ^ 2 * (n - 1) ≠ 0 := by
          rw [hn]; convert hdet using 2; ring
        refine ⟨?_, ?_, ?_⟩
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hd)
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hd)
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left hd)
  exact ⟨PowerSeries.ext fun n => (key n).1, PowerSeries.ext fun n => (key n).2.1,
    PowerSeries.ext fun n => (key n).2.2⟩

/-! ## 10. Existence of the normalised formal solution -/

/-- Explicit inverse of the order-`n` matrix: adjugate divided by `72 n² (n - 1)`. -/
def solve3 (n y₁ y₂ y₃ : ℚ) : ℚ × ℚ × ℚ :=
  (((6 * n ^ 2 - 5 * n - 1) * y₁ + (1 - 2 * n) * y₂ + y₃) / (72 * n ^ 2 * (n - 1)),
    ((2 * n - 2) * y₁ + (24 * n ^ 2 - 16 * n + 2) * y₂ + (2 - 12 * n) * y₃) /
      (72 * n ^ 2 * (n - 1)),
    ((3 * n - 3) * y₁ + (3 - 24 * n) * y₂ + (36 * n ^ 2 - 18 * n + 3) * y₃) /
      (72 * n ^ 2 * (n - 1)))

theorem solve3_spec {n y₁ y₂ y₃ : ℚ} (hd : 72 * n ^ 2 * (n - 1) ≠ 0) :
    (12 * n - 2) * (solve3 n y₁ y₂ y₃).1 + (solve3 n y₁ y₂ y₃).2.1 = y₁ ∧
      -(solve3 n y₁ y₂ y₃).1 + (3 * n - 1) * (solve3 n y₁ y₂ y₃).2.1 +
        (solve3 n y₁ y₂ y₃).2.2 = y₂ ∧
      -(solve3 n y₁ y₂ y₃).1 + 2 * (solve3 n y₁ y₂ y₃).2.1 +
        (2 * n - 1) * (solve3 n y₁ y₂ y₃).2.2 = y₃ := by
  have hn : n ≠ 0 := by rintro rfl; simp at hd
  have hn1 : n - 1 ≠ 0 := by intro h; rw [h, mul_zero] at hd; exact hd rfl
  simp only [solve3]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Coefficients `(pₙ, qₙ, rₙ)` of the normalised formal solution, by recursion on `n`. -/
def eisCoeff : ℕ → ℚ × ℚ × ℚ
  | 0 => (1, 1, 1)
  | 1 => (-24, 240, -504)
  | m + 2 =>
    let f : ℕ → ℚ × ℚ × ℚ := fun k => if _hk : k < m + 2 then eisCoeff k else 0
    solve3 ((m : ℚ) + 2) (inner (fun k => (f k).1) (fun k => (f k).1) m)
      (inner (fun k => (f k).1) (fun k => (f k).2.1) m)
      (inner (fun k => (f k).1) (fun k => (f k).2.2) m -
        inner (fun k => (f k).2.1) (fun k => (f k).2.1) m)
termination_by n => n

theorem inner_congr_lt {a b a' b' : ℕ → ℚ} {m : ℕ} (ha : ∀ k < m + 2, a k = a' k)
    (hb : ∀ k < m + 2, b k = b' k) : inner a b m = inner a' b' m := by
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.mem_antidiagonal] at hx
  rw [ha _ (by omega), hb _ (by omega)]

theorem eisCoeff_add_two (m : ℕ) :
    eisCoeff (m + 2) =
      solve3 ((m : ℚ) + 2) (inner (fun k => (eisCoeff k).1) (fun k => (eisCoeff k).1) m)
        (inner (fun k => (eisCoeff k).1) (fun k => (eisCoeff k).2.1) m)
        (inner (fun k => (eisCoeff k).1) (fun k => (eisCoeff k).2.2) m -
          inner (fun k => (eisCoeff k).2.1) (fun k => (eisCoeff k).2.1) m) := by
  rw [eisCoeff]
  have hf : ∀ (g : ℚ × ℚ × ℚ → ℚ), ∀ k < m + 2,
      g (if _hk : k < m + 2 then eisCoeff k else 0) = g (eisCoeff k) := by
    intro g k hk; simp [hk]
  simp only
  rw [inner_congr_lt (hf _) (hf _), inner_congr_lt (hf _) (hf (fun x => x.2.1)),
    inner_congr_lt (hf _) (hf (fun x => x.2.2)),
    inner_congr_lt (hf (fun x => x.2.1)) (hf (fun x => x.2.1))]

/-- Formal `E₂`: the `p`-component of the normalised solution. -/
noncomputable def E2s : PowerSeries ℚ := PowerSeries.mk fun n => (eisCoeff n).1
/-- Formal `E₄`: the `q`-component of the normalised solution. -/
noncomputable def E4s : PowerSeries ℚ := PowerSeries.mk fun n => (eisCoeff n).2.1
/-- Formal `E₆`: the `r`-component of the normalised solution. -/
noncomputable def E6s : PowerSeries ℚ := PowerSeries.mk fun n => (eisCoeff n).2.2

/-- **Existence:** `(E2s, E4s, E6s)` solves the Ramanujan system. -/
theorem eisenstein_isRamanujanSolution : IsRamanujanSolution E2s E4s E6s := by
  have h0 : ∀ s ∈ [E2s, E4s, E6s], PowerSeries.coeff 0 s = 1 := by
    simp [E2s, E4s, E6s, eisCoeff]
  have hp0 := h0 E2s (by simp)
  have hq0 := h0 E4s (by simp)
  have hr0 := h0 E6s (by simp)
  refine ⟨PowerSeries.ext fun n => ?_, PowerSeries.ext fun n => ?_,
    PowerSeries.ext fun n => ?_⟩
  all_goals
    rcases n with _ | _ | m
    · simp [coeff_qDeriv, pow_two, E2s, E4s, E6s, eisCoeff]
    · simp [coeff_qDeriv, pow_two, coeff_one_mul', E2s, E4s, E6s, eisCoeff]; norm_num
    · have hd : (72 : ℚ) * ((m : ℚ) + 2) ^ 2 * ((m : ℚ) + 2 - 1) ≠ 0 := by
        have : (m : ℚ) + 2 - 1 = (m : ℚ) + 1 := by ring
        rw [this]; positivity
      obtain ⟨s1, s2, s3⟩ := solve3_spec (y₁ :=
          inner (fun k => (eisCoeff k).1) (fun k => (eisCoeff k).1) m)
        (y₂ := inner (fun k => (eisCoeff k).1) (fun k => (eisCoeff k).2.1) m)
        (y₃ := inner (fun k => (eisCoeff k).1) (fun k => (eisCoeff k).2.2) m -
          inner (fun k => (eisCoeff k).2.1) (fun k => (eisCoeff k).2.1) m) hd
      rw [← eisCoeff_add_two] at s1 s2 s3
      simp only [coeff_qDeriv, map_smul, map_sub, pow_two, coeff_mul_add_two, smul_eq_mul,
        hp0, hq0, hr0]
      simp only [E2s, E4s, E6s, PowerSeries.coeff_mk]
      push_cast
      first
        | linear_combination (1 / 12 : ℚ) * s1
        | linear_combination (1 / 3 : ℚ) * s2
        | linear_combination (1 / 2 : ℚ) * s3

/-- The normalised formal solution has `coeff 1 E2s = -24`. -/
theorem coeff_one_E2s : PowerSeries.coeff 1 E2s = -24 := by simp [E2s, eisCoeff]

/-- **Existence and uniqueness:** there is exactly one formal solution of the Ramanujan system
with constant terms `(1, 1, 1)` and `coeff 1 p = -24`. -/
theorem existsUnique_ramanujan_solution :
    ∃! s : PowerSeries ℚ × PowerSeries ℚ × PowerSeries ℚ,
      IsRamanujanSolution s.1 s.2.1 s.2.2 ∧ PowerSeries.coeff 0 s.1 = 1 ∧
        PowerSeries.coeff 0 s.2.1 = 1 ∧ PowerSeries.coeff 0 s.2.2 = 1 ∧
        PowerSeries.coeff 1 s.1 = -24 := by
  refine ⟨(E2s, E4s, E6s), ⟨eisenstein_isRamanujanSolution, by simp [E2s, eisCoeff],
    by simp [E4s, eisCoeff], by simp [E6s, eisCoeff], coeff_one_E2s⟩, ?_⟩
  rintro ⟨p, q, r⟩ ⟨h, hp0, hq0, hr0, hp1⟩
  obtain ⟨e1, e2, e3⟩ := solution_unique h eisenstein_isRamanujanSolution hp0 hq0 hr0
    (by simp [E2s, eisCoeff]) (by simp [E4s, eisCoeff]) (by simp [E6s, eisCoeff])
    (hp1.trans coeff_one_E2s.symm)
  exact Prod.ext e1 (Prod.ext e2 e3)

/-- The discriminant series of the normalised solution is `1728 q + O(q²)`, in particular
nonzero; this is the formal shadow of `Δ(τ) = q ∏ (1 - qⁿ)²⁴ ≠ 0`. -/
theorem eisenstein_delta_series :
    PowerSeries.coeff 0 (E4s ^ (3 : ℕ) - E6s ^ (2 : ℕ)) = 0 ∧
      PowerSeries.coeff 1 (E4s ^ (3 : ℕ) - E6s ^ (2 : ℕ)) = 1728 ∧
      E4s ^ (3 : ℕ) - E6s ^ (2 : ℕ) ≠ 0 :=
  have hp0 : PowerSeries.coeff 0 E2s = 1 := by simp [E2s, eisCoeff]
  have hq0 : PowerSeries.coeff 0 E4s = 1 := by simp [E4s, eisCoeff]
  have hr0 : PowerSeries.coeff 0 E6s = 1 := by simp [E6s, eisCoeff]
  ⟨(low_order_coeffs eisenstein_isRamanujanSolution hp0 hq0 hr0 coeff_one_E2s).2.2.1,
    (low_order_coeffs eisenstein_isRamanujanSolution hp0 hq0 hr0 coeff_one_E2s).2.2.2,
    delta_series_ne_zero eisenstein_isRamanujanSolution hp0 hq0 hr0 coeff_one_E2s⟩

/-! ## 11. Order-`2` and order-`3` coefficients (agree with `-24 σ₁`, `240 σ₃`, `-504 σ₅`) -/

theorem eisCoeff_two : eisCoeff 2 = (-72, 2160, -16632) := by
  rw [eisCoeff_add_two]
  simp [inner, solve3, eisCoeff]
  norm_num

theorem eisCoeff_three : eisCoeff 3 = (-96, 6720, -122976) := by
  rw [eisCoeff_add_two]
  simp [inner, solve3, Finset.Nat.antidiagonal_succ, eisCoeff_two, eisCoeff]
  norm_num

theorem eisCoeff_divisor_sums (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) :
    eisCoeff n = (-24 * (ArithmeticFunction.sigma 1 n : ℚ),
      240 * (ArithmeticFunction.sigma 3 n : ℚ), -504 * (ArithmeticFunction.sigma 5 n : ℚ)) := by
  have h2 : Nat.divisors 2 = {1, 2} := by decide
  have h3 : Nat.divisors 3 = {1, 3} := by decide
  interval_cases n
  · simp [eisCoeff, ArithmeticFunction.sigma_apply]
  · rw [eisCoeff_two]; simp [ArithmeticFunction.sigma_apply, h2]; norm_num
  · rw [eisCoeff_three]; simp [ArithmeticFunction.sigma_apply, h3]; norm_num

end PiTower.EisensteinQSeries
