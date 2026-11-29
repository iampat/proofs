import PiTower.Verified.RamanujanDarbouxUniqueness

/-!
# Nesterenko 1996 Lemma 3.2: Weighted-Homogeneous `ramanujanDeriv`-Invariant Prime Ideals & Cuspidal First-Integral Orbits
(`PiTower.Verified.RamanujanHomogeneousInvariantPrimes`)

Clean-room Lean 4 formalization of Wave-14 Task `R5.18a` (Nesterenko 1996, *Mat. Sb.* 187(9),
Lemma 3.2) on the Ramanujan differential polynomial ring `(ℚ[P, Q, R], ramanujanDeriv)` with
`P = X 0`, `Q = X 1`, `R = X 2`, modular discriminant `Δ = Q³ - R²`, and modular weights
`wt = ![2, 4, 6]`:

1. **Part 1 — Variable-`P` Elimination Without Homogeneity (`exists_mem_QR_of_invariant_prime`):**
   - Identifies `ℚ[P, Q, R] ≃ₐ[ℚ] (ℚ[Q, R])[P]` via `toPolyP = MvPolynomial.finSuccEquiv ℚ 2`
     with `P`-degree `degP` and coefficient embedding `embedQR : (X 0, X 1) ↦ (Q, R)`.
   - Proves elementary univariate pseudo-division (`exists_C_leadingCoeff_pow_mul_eq_add`) over any
     commutative ring `A`: `(f.leadingCoeff)^k * g = q * f + r` with `r = 0 ∨ r.natDegree < f.natDegree`.
   - Proves `exists_irreducible_mem_dvd_of_mem_isPrime` by well-founded induction on `DvdNotUnit`.
   - Combining minimal `P`-degree selection in `I`, UFD primality of irreducible factors in
     `ℚ[P, Q, R]`, pseudo-division of `ramanujanDeriv F` by `F` in `(ℚ[Q, R])[P]`, and Nesterenko's
     Lemma 3.1 (`RamanujanDarbouxUniqueness.ramanujan_irreducible_darboux_iff`), proves that **every**
     nonzero `ramanujanDeriv`-invariant prime ideal `I` of `ℚ[P, Q, R]` (not assumed
     weighted-homogeneous!) contains a nonzero polynomial `embedQR G` in `ℚ[Q, R]`
     (`exists_mem_QR_of_invariant_prime`).

2. **Part 2 — Nesterenko 1996 Lemma 3.2 (`delta_mem_of_homogeneous_invariant_prime`) & The Four
   Canonical Weighted-Homogeneous Invariant Primes:**
   - Proves the universal weighted Euler identity (`euler_WH`), the derivation decomposition
     `12 * ramanujanDeriv G = (P² - Q) * ∂_P G + 4 * (P Q - R) * ∂_Q G + 6 * (P R - Q²) * ∂_R G`
     (`twelve_mul_ramanujanDeriv_eq`), and the two exact Cramer identities
     `six_mul_delta_mul_pderiv_R` and `four_mul_delta_mul_pderiv_Q` expressing `6 * Δ * ∂_R G` and
     `4 * Δ * ∂_Q G` as `ℚ[P, Q, R]`-linear combinations of `G`, `ramanujanDeriv G`, and `∂_P G`.
   - Deduces by strong induction on weight `w` (`delta_mem_of_WH_pderiv_zero_mem`) that any
     `ramanujanDeriv`-invariant prime ideal containing a nonzero `P`-free weighted-homogeneous
     polynomial contains `Δ = Q³ - R²`.
   - Combines Part 1 with weighted-homogeneous projection `wtComp` to prove Nesterenko's Lemma 3.2
     (`delta_mem_of_homogeneous_invariant_prime` / `span_delta_le_of_homogeneous_invariant_prime`):
     every nonzero weighted-homogeneous `ramanujanDeriv`-invariant prime ideal of `ℚ[P, Q, R]`
     contains `Δ`.
   - Certifies the four distinct nonzero weighted-homogeneous `ramanujanDeriv`-invariant prime ideals
     containing `Δ`: height-1 `Ideal.span {Δ}`, height-2 `qrIdeal = Ideal.span {Q, R}` and
     `cuspCurveIdeal = Ideal.span {Q - P², R - P³}`, and height-3
     `maxOriginIdeal = Ideal.span {P, Q, R}`.

3. **Part 3 — Cuspidal Rational First Integral `(u - t)² / t` & Infinite Non-Homogeneous Height-2
   Invariant Prime Family (`O3` Sharpness Witnesses):**
   - Proves the exact bilinear first-integral identity
     `t * cuspDeriv ((u - t)²) = (u - t)² * cuspDeriv t` (`cusp_first_integral_bilinear`) on the
     cuspidal quotient `(ℚ[u, t], cuspDeriv)`.
   - Defines the level-curve parametrization `cuspOrbitParam c : ℚ[P, Q, R] →ₐ[ℚ] ℚ[X]` sending
     `(P, Q, R) ↦ (X + c⁻¹ X², c⁻² X⁴, c⁻³ X⁶)` and proves that it intertwines `ramanujanDeriv`
     with `cuspOrbitDeriv = ((1/12) X²) d/dX` (`cuspOrbitParam_intertwine`).
   - Proves that `cuspOrbitIdeal c = RingHom.ker (cuspOrbitParam c).toRingHom` is a nonzero
     `ramanujanDeriv`-invariant prime ideal containing `Δ`, along with the non-homogeneous first-integral
     relations `(P * Q - R)² - C c * Q * R ∈ cuspOrbitIdeal c` and
     `(P * Q - R)⁴ - C (c²) * Q⁵ ∈ cuspOrbitIdeal c`.
   - Proves `O3` witnesses `o3_cuspOrbitIdeal_not_homogeneous`, `o3_cuspOrbitIdeal_injective`,
     `o3_infinite_nonhomogeneous_invariant_primes`, `o3_cuspOrbitIdeal_ne_span_delta`, and
     `o3_QR_ideal_homogeneous_invariant_prime`.
-/

namespace PiTower.RamanujanHomogeneousInvariantPrimes

open MvPolynomial PiTower.RamanujanDifferentialRing PiTower.EisensteinQSeries
  PiTower.RamanujanDarbouxUniqueness

/-! ## Part 1. Variable-`P` Elimination Without Homogeneity (`exists_mem_QR_of_invariant_prime`) -/

/-- Univariate polynomial view `ℚ[P, Q, R] ≃ₐ[ℚ] (ℚ[Q, R])[P]` treating `P = X 0` as the main
variable over the coefficient ring `ℚ[Q, R] = MvPolynomial (Fin 2) ℚ`. -/
noncomputable abbrev toPolyP :
    MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.finSuccEquiv ℚ 2

/-- Degree in `P = X 0` of a polynomial `F ∈ ℚ[P, Q, R]`. -/
noncomputable def degP (F : MvPolynomial (Fin 3) ℚ) : ℕ :=
  (toPolyP F).natDegree

/-- Algebra embedding `ℚ[Q, R] →ₐ[ℚ] ℚ[P, Q, R]` sending `(X 0, X 1) ↦ (Q, R)`. -/
noncomputable def embedQR : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  aeval ![Q, R]

theorem toPolyP_embedQR (G : MvPolynomial (Fin 2) ℚ) :
    toPolyP (embedQR G) = Polynomial.C G := by
  have hcomp : toPolyP.toAlgHom.comp embedQR = Polynomial.CAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · show toPolyP (embedQR (X 0)) = Polynomial.C (X 0)
      simpa [embedQR, Q, toPolyP] using
        MvPolynomial.finSuccEquiv_X_succ (R := ℚ) (j := (0 : Fin 2))
    · show toPolyP (embedQR (X 1)) = Polynomial.C (X 1)
      simpa [embedQR, R, toPolyP] using
        MvPolynomial.finSuccEquiv_X_succ (R := ℚ) (j := (1 : Fin 2))
  exact AlgHom.congr_fun hcomp G

theorem toPolyP_symm_C (G : MvPolynomial (Fin 2) ℚ) :
    toPolyP.symm (Polynomial.C G) = embedQR G := by
  apply toPolyP.injective
  rw [AlgEquiv.apply_symm_apply, toPolyP_embedQR]

theorem embedQR_injective : Function.Injective embedQR := by
  intro G₁ G₂ h
  have hC : (Polynomial.C G₁ : Polynomial (MvPolynomial (Fin 2) ℚ)) = Polynomial.C G₂ := by
    rw [← toPolyP_embedQR, ← toPolyP_embedQR, h]
  exact Polynomial.C_injective hC

theorem embedQR_ne_zero {G : MvPolynomial (Fin 2) ℚ} (hG : G ≠ 0) :
    embedQR G ≠ 0 :=
  fun h => hG (embedQR_injective (h.trans (map_zero embedQR).symm))

theorem degP_embedQR (G : MvPolynomial (Fin 2) ℚ) :
    degP (embedQR G) = 0 := by
  simp [degP, toPolyP_embedQR]

/-- Every polynomial `F ∈ ℚ[P, Q, R]` with `degP F = 0` lies in the image of `embedQR`. -/
theorem exists_embedQR_of_degP_eq_zero {F : MvPolynomial (Fin 3) ℚ} (hF : degP F = 0) :
    ∃ G : MvPolynomial (Fin 2) ℚ, embedQR G = F := by
  refine ⟨(toPolyP F).coeff 0, ?_⟩
  rw [← toPolyP_symm_C, ← Polynomial.eq_C_of_natDegree_eq_zero hF, AlgEquiv.symm_apply_apply]

/-- Every polynomial in the image of `embedQR` has vanishing partial derivative with respect to `P`. -/
theorem pderiv_zero_embedQR (G : MvPolynomial (Fin 2) ℚ) :
    pderiv 0 (embedQR G) = 0 := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
  | add p q hp hq =>
    simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp, smul_zero, add_zero]
    fin_cases i <;> simp [embedQR, Q, R, pderiv_X]

theorem degP_mul {F G : MvPolynomial (Fin 3) ℚ} (hF : F ≠ 0) (hG : G ≠ 0) :
    degP (F * G) = degP F + degP G := by
  have hf : toPolyP F ≠ 0 := fun h => hF (toPolyP.injective (h.trans (map_zero toPolyP).symm))
  have hg : toPolyP G ≠ 0 := fun h => hG (toPolyP.injective (h.trans (map_zero toPolyP).symm))
  simp [degP, map_mul, Polynomial.natDegree_mul hf hg]

theorem degP_le_of_dvd {F G : MvPolynomial (Fin 3) ℚ} (h : F ∣ G) (hG : G ≠ 0) :
    degP F ≤ degP G := by
  rcases h with ⟨K, rfl⟩
  have hF : F ≠ 0 := left_ne_zero_of_mul hG
  have hK : K ≠ 0 := right_ne_zero_of_mul hG
  rw [degP_mul hF hK]
  omega

theorem degP_delta : degP Δ = 0 := by
  have h : Δ = embedQR (X 0 ^ (3 : ℕ) - X 1 ^ (2 : ℕ)) := by
    simp [Δ, embedQR]
  rw [h, degP_embedQR]

/-- In any integral domain with well-founded non-unit divisibility (`WfDvdMonoid`), every nonzero
element of a prime ideal `I` is divisible by an irreducible element belonging to `I`. -/
theorem exists_irreducible_mem_dvd_of_mem_isPrime
    {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    {I : Ideal R} (hI : I.IsPrime) {a : R} (ha : a ∈ I) (ha0 : a ≠ 0) :
    ∃ p ∈ I, Irreducible p ∧ p ∣ a := by
  induction a using (wellFounded_dvdNotUnit (α := R)).induction with
  | h a ih =>
    have hnu : ¬ IsUnit a := fun hu => hI.ne_top (Ideal.eq_top_of_isUnit_mem I ha hu)
    by_cases hirr : Irreducible a
    · exact ⟨a, ha, hirr, dvd_rfl⟩
    · rw [irreducible_iff] at hirr
      push Not at hirr
      rcases hirr hnu with ⟨b, c, rfl, hnb, hnc⟩
      have hb0 : b ≠ 0 := left_ne_zero_of_mul ha0
      have hc0 : c ≠ 0 := right_ne_zero_of_mul ha0
      rcases hI.mem_or_mem ha with hb | hc
      · obtain ⟨p, hpI, hpirr, hpb⟩ := ih b ⟨hb0, c, hnc, rfl⟩ hb hb0
        exact ⟨p, hpI, hpirr, dvd_trans hpb (dvd_mul_right b c)⟩
      · obtain ⟨p, hpI, hpirr, hpc⟩ := ih c ⟨hc0, b, hnb, mul_comm b c⟩ hc hc0
        exact ⟨p, hpI, hpirr, dvd_trans hpc (dvd_mul_left c b)⟩

/-- **Elementary Univariate Pseudo-Division (`exists_C_leadingCoeff_pow_mul_eq_add`):**
Over any commutative ring `A`, for any `f, g ∈ A[X]`, there exist `k : ℕ` and `q, r ∈ A[X]`
such that `C (f.leadingCoeff ^ k) * g = q * f + r` with `r = 0 ∨ r.natDegree < f.natDegree`. -/
theorem exists_C_leadingCoeff_pow_mul_eq_add
    {A : Type*} [CommRing A] (f : Polynomial A) :
    ∀ (n : ℕ) (g : Polynomial A), g.natDegree ≤ n →
      ∃ (k : ℕ) (q r : Polynomial A),
        Polynomial.C (f.leadingCoeff ^ k) * g = q * f + r ∧
          (r = 0 ∨ r.natDegree < f.natDegree) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hdeg
    by_cases hg0 : g = 0
    · refine ⟨0, 0, 0, by simp [hg0], Or.inl rfl⟩
    · by_cases hlt : g.natDegree < f.natDegree
      · refine ⟨0, 0, g, by simp, Or.inr hlt⟩
      · have hle : f.natDegree ≤ g.natDegree := Nat.le_of_not_lt hlt
        set m := g.natDegree - f.natDegree
        set g₁ := Polynomial.C f.leadingCoeff * g -
          Polynomial.C g.leadingCoeff * (Polynomial.X ^ m * f)
        have hg₁_coeff : ∀ i, g.natDegree ≤ i → g₁.coeff i = 0 := by
          intro i hi
          simp only [g₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow_mul']
          rcases eq_or_lt_of_le hi with rfl | hgt
          · have hle_m : m ≤ g.natDegree := Nat.sub_le _ _
            rw [ite_eq_left hle_m, Nat.sub_sub_self hle, Polynomial.leadingCoeff,
              Polynomial.leadingCoeff, mul_comm, sub_self]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, zero_sub, neg_eq_zero]
            by_cases hmi : m ≤ i
            · rw [ite_eq_left hmi, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
            · rw [ite_eq_right hmi, mul_zero]
        by_cases hg₁0 : g₁ = 0
        · refine ⟨1, Polynomial.C g.leadingCoeff * Polynomial.X ^ m, 0, ?_, Or.inl rfl⟩
          rw [pow_one, add_zero, mul_assoc, ← sub_eq_zero]
          exact hg₁0
        · have hg₁_lt : g₁.natDegree < g.natDegree := by
            by_contra hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hg₁0
              (hg₁_coeff g₁.natDegree (Nat.le_of_not_lt hge))
          obtain ⟨k₁, q₁, r, heq₁, hr⟩ :=
            ih g₁.natDegree (lt_of_lt_of_le hg₁_lt hdeg) g₁ le_rfl
          refine ⟨k₁ + 1, q₁ + Polynomial.C (f.leadingCoeff ^ k₁) *
            Polynomial.C g.leadingCoeff * Polynomial.X ^ m, r, ?_, hr⟩
          rw [pow_succ, Polynomial.C_mul]
          linear_combination heq₁

/-- Every nonzero `ramanujanDeriv`-invariant prime ideal `I` of `ℚ[P, Q, R]` (without any
homogeneity assumption) contains a nonzero element of `P`-degree `0`. -/
theorem exists_degP_eq_zero_mem_of_invariant_prime
    {I : Ideal (MvPolynomial (Fin 3) ℚ)} (hI_ne : I ≠ ⊥) (hI : I.IsPrime)
    (hinv : ∀ F ∈ I, ramanujanDeriv F ∈ I) :
    ∃ F ∈ I, F ≠ 0 ∧ degP F = 0 := by
  classical
  have hex₀ : ∃ H₀ ∈ I, H₀ ≠ 0 := by
    by_contra! h
    apply hI_ne
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨h x, fun hx => hx.symm ▸ I.zero_mem⟩
  obtain ⟨H₀, hH₀_mem, hH₀_ne⟩ := hex₀
  have hex : ∃ d : ℕ, ∃ H ∈ I, H ≠ 0 ∧ degP H = d :=
    ⟨degP H₀, H₀, hH₀_mem, hH₀_ne, rfl⟩
  set d := Nat.find hex
  obtain ⟨H, hH_mem, hH_ne, hH_deg⟩ := Nat.find_spec hex
  have hmin : ∀ K ∈ I, K ≠ 0 → d ≤ degP K := by
    intro K hK_mem hK_ne
    exact Nat.find_min' hex ⟨K, hK_mem, hK_ne, rfl⟩
  rcases eq_or_ne d 0 with hd0 | hd_ne
  · exact ⟨H, hH_mem, hH_ne, hH_deg.trans hd0⟩
  · exfalso
    obtain ⟨F, hF_mem, hF_irr, hFH⟩ :=
      exists_irreducible_mem_dvd_of_mem_isPrime hI hH_mem hH_ne
    have hF_ne : F ≠ 0 := hF_irr.ne_zero
    have hF_deg : degP F = d :=
      le_antisymm ((degP_le_of_dvd hFH hH_ne).trans (le_of_eq hH_deg)) (hmin F hF_mem hF_ne)
    set f := toPolyP F
    set g := toPolyP (ramanujanDeriv F)
    have hf_ne : f ≠ 0 := fun h => hF_ne (toPolyP.injective (h.trans (map_zero toPolyP).symm))
    obtain ⟨k, q, r, hdiv, hr⟩ :=
      exists_C_leadingCoeff_pow_mul_eq_add f g.natDegree g le_rfl
    set a := f.leadingCoeff
    have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    set Q_quot := toPolyP.symm q
    set R_rem := toPolyP.symm r
    have hpull : embedQR a ^ k * ramanujanDeriv F = Q_quot * F + R_rem := by
      have h1 := congrArg toPolyP.symm hdiv
      rw [map_mul, map_add, map_mul, toPolyP_symm_C, map_pow,
        AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h1
      exact h1
    have hR_mem : R_rem ∈ I := by
      have hsub : R_rem = embedQR a ^ k * ramanujanDeriv F - Q_quot * F := by
        linear_combination -hpull
      rw [hsub]
      exact Submodule.sub_mem I
        (Ideal.mul_mem_left I _ (hinv F hF_mem))
        (Ideal.mul_mem_left I _ hF_mem)
    have hr0 : r = 0 := by
      rcases hr with hr0 | hlt
      · exact hr0
      · by_contra hr_ne
        have hR_ne : R_rem ≠ 0 :=
          fun h => hr_ne (toPolyP.symm.injective (h.trans (map_zero toPolyP.symm).symm))
        have hdeg_R : degP R_rem = r.natDegree := by
          simp [degP, R_rem]
        have hle := hmin R_rem hR_mem hR_ne
        have : r.natDegree < d := hlt.trans_eq hF_deg
        omega
    have hR0 : R_rem = 0 := by simp [R_rem, hr0]
    rw [hR0, add_zero] at hpull
    have hdvd_mul : F ∣ embedQR a ^ k * ramanujanDeriv F := ⟨Q_quot, by rw [hpull, mul_comm]⟩
    have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr
    have hnot_dvd_a : ¬ (F ∣ embedQR a) := by
      intro hdvd_a
      have hle := degP_le_of_dvd hdvd_a (embedQR_ne_zero ha_ne)
      rw [hF_deg, degP_embedQR] at hle
      exact hd_ne (Nat.eq_zero_of_le_zero hle)
    have hnot_dvd_ak : ¬ (F ∣ embedQR a ^ k) :=
      fun h => hnot_dvd_a (hF_prime.dvd_of_dvd_pow h)
    have hdvd_DF : F ∣ ramanujanDeriv F :=
      (hF_prime.dvd_or_dvd hdvd_mul).resolve_left hnot_dvd_ak
    have hassoc : Associated F Δ :=
      (ramanujan_irreducible_darboux_iff hF_irr).mp hdvd_DF
    have hle_delta := degP_le_of_dvd hassoc.dvd delta_ne_zero
    rw [hF_deg, degP_delta] at hle_delta
    exact hd_ne (Nat.eq_zero_of_le_zero hle_delta)

/-- **Part 1 Main Theorem (`exists_mem_QR_of_invariant_prime`, Without Homogeneity):**
Every nonzero `ramanujanDeriv`-invariant prime ideal `I` of `ℚ[P, Q, R]` contains a nonzero
polynomial `embedQR G` in the subring `ℚ[Q, R]`. -/
theorem exists_mem_QR_of_invariant_prime
    {I : Ideal (MvPolynomial (Fin 3) ℚ)} (hI_ne : I ≠ ⊥) (hI : I.IsPrime)
    (hinv : ∀ F ∈ I, ramanujanDeriv F ∈ I) :
    ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ embedQR G ∈ I := by
  obtain ⟨F, hF_mem, hF_ne, hF_deg⟩ :=
    exists_degP_eq_zero_mem_of_invariant_prime hI_ne hI hinv
  obtain ⟨G, rfl⟩ := exists_embedQR_of_degP_eq_zero hF_deg
  refine ⟨G, ?_, hF_mem⟩
  rintro rfl
  exact hF_ne (map_zero embedQR)

/-! ## Part 2. Nesterenko 1996 Lemma 3.2 (`delta_mem_of_homogeneous_invariant_prime`) & The Four
Canonical Weighted-Homogeneous Invariant Primes -/

/-- An ideal `I` of `ℚ[P, Q, R]` is weighted-homogeneous (for modular weights `wt = ![2, 4, 6]`)
if it is closed under all weighted-homogeneous projections `wtComp w`. -/
def IsWeightedHomogeneousIdeal (I : Ideal (MvPolynomial (Fin 3) ℚ)) : Prop :=
  ∀ F ∈ I, ∀ w : ℕ, wtComp w F ∈ I

theorem X_mul_pderiv_monomial (i : Fin 3) (d : Fin 3 →₀ ℕ) (r : ℚ) :
    X i * pderiv i (monomial d r) = C (d i : ℚ) * monomial d r := by
  rw [pderiv_monomial, X, C_mul_monomial, monomial_mul_monomial]
  rcases eq_or_ne (d i) 0 with h0 | hne
  · simp [h0]
  · have hadd : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp; omega
      · simp [hij]
    rw [hadd, one_mul, mul_comm]

/-- **Weighted Euler Identity (`euler_WH`):** For any polynomial `G ∈ ℚ[P, Q, R]` that is
weighted-homogeneous of modular weight `w` (`wt = ![2, 4, 6]`),
`C w * G = 2 * P * ∂_P G + 4 * Q * ∂_Q G + 6 * R * ∂_R G`. -/
theorem euler_WH {G : MvPolynomial (Fin 3) ℚ} {w : ℕ} (hG : WH G w) :
    C (w : ℚ) * G =
      2 * P * pderiv 0 G + 4 * Q * pderiv 1 G + 6 * R * pderiv 2 G := by
  induction hG using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq =>
    simp only [map_add, mul_add]
    linear_combination ihp + ihq
  | monomial d r hr =>
    have hw : (w : ℚ) = 2 * (d 0 : ℚ) + 4 * (d 1 : ℚ) + 6 * (d 2 : ℚ) := by
      have h1 : 2 * d 0 + 4 * d 1 + 6 * d 2 = w := by rw [← weight_wt_apply, hr]
      exact_mod_cast h1.symm
    have h0 := X_mul_pderiv_monomial 0 d r
    have h1 := X_mul_pderiv_monomial 1 d r
    have h2 := X_mul_pderiv_monomial 2 d r
    dsimp only [P, Q, R]
    calc
      C (w : ℚ) * monomial d r
        = 2 * (C (d 0 : ℚ) * monomial d r) +
          4 * (C (d 1 : ℚ) * monomial d r) +
          6 * (C (d 2 : ℚ) * monomial d r) := by
            rw [hw]
            simp only [map_add, map_mul, map_ofNat]
            ring
      _ = 2 * X 0 * pderiv 0 (monomial d r) +
          4 * X 1 * pderiv 1 (monomial d r) +
          6 * X 2 * pderiv 2 (monomial d r) := by
            rw [← h0, ← h1, ← h2]
            ring

/-- Partial-derivative expansion of `12 * ramanujanDeriv G` for every `G ∈ ℚ[P, Q, R]`. -/
theorem twelve_mul_ramanujanDeriv_eq (G : MvPolynomial (Fin 3) ℚ) :
    12 * ramanujanDeriv G =
      (P ^ (2 : ℕ) - Q) * pderiv 0 G +
        4 * (P * Q - R) * pderiv 1 G +
        6 * (P * R - Q ^ (2 : ℕ)) * pderiv 2 G := by
  have hD :
      (12 : MvPolynomial (Fin 3) ℚ) • ramanujanDeriv =
        (P ^ (2 : ℕ) - Q) • pderiv 0 +
          (4 * (P * Q - R)) • pderiv 1 +
          (6 * (P * R - Q ^ (2 : ℕ))) • pderiv 2 := by
    apply MvPolynomial.derivation_ext
    intro i
    have h12 : (12 : MvPolynomial (Fin 3) ℚ) * C (1 / 12) = 1 := by
      rw [← map_ofNat C, ← map_mul]; norm_num
    have h3 : (12 : MvPolynomial (Fin 3) ℚ) * C (1 / 3) = 4 := by
      rw [← map_ofNat C, ← map_mul]; norm_num; exact map_ofNat C 4
    have h2 : (12 : MvPolynomial (Fin 3) ℚ) * C (1 / 2) = 6 := by
      rw [← map_ofNat C, ← map_mul]; norm_num; exact map_ofNat C 6
    fin_cases i
    · show ((12 : MvPolynomial (Fin 3) ℚ) • ramanujanDeriv) P = _
      simp only [smul_apply, add_apply, smul_eq_mul,
        ramanujanDeriv_P, Algebra.smul_def, ← C_eq_algebraMap, ← mul_assoc, h12, one_mul]
      simp [P, Q, R, pderiv_X]
    · show ((12 : MvPolynomial (Fin 3) ℚ) • ramanujanDeriv) Q = _
      simp only [smul_apply, add_apply, smul_eq_mul,
        ramanujanDeriv_Q, Algebra.smul_def, ← C_eq_algebraMap, ← mul_assoc, h3]
      simp [P, Q, R, pderiv_X]
    · show ((12 : MvPolynomial (Fin 3) ℚ) • ramanujanDeriv) R = _
      simp only [smul_apply, add_apply, smul_eq_mul,
        ramanujanDeriv_R, Algebra.smul_def, ← C_eq_algebraMap, ← mul_assoc, h2]
      simp [P, Q, R, pderiv_X]
  have h := Derivation.congr_fun hD G
  simpa only [smul_apply, add_apply, smul_eq_mul] using h

/-- **Universal Cramer Identity for `∂_R G` (`six_mul_delta_mul_pderiv_R`):**
Eliminating `∂_Q G` between `euler_WH` and `twelve_mul_ramanujanDeriv_eq` expresses
`6 * Δ * ∂_R G` as an explicit `ℚ[P, Q, R]`-linear combination of `G`, `ramanujanDeriv G`, and `∂_P G`. -/
theorem six_mul_delta_mul_pderiv_R {G : MvPolynomial (Fin 3) ℚ} {w : ℕ} (hG : WH G w) :
    6 * Δ * pderiv 2 G =
      Q * (C (w : ℚ) * P * G - 12 * ramanujanDeriv G) -
        C (w : ℚ) * R * G -
        (Q * (P ^ (2 : ℕ) + Q) - 2 * P * R) * pderiv 0 G := by
  have hE := euler_WH hG
  have hT := twelve_mul_ramanujanDeriv_eq G
  dsimp only [Δ]
  linear_combination (R - P * Q) * hE + Q * hT

/-- **Universal Cramer Identity for `∂_Q G` (`four_mul_delta_mul_pderiv_Q`):**
Eliminating `∂_R G` between `euler_WH` and `twelve_mul_ramanujanDeriv_eq` expresses
`4 * Δ * ∂_Q G` as an explicit `ℚ[P, Q, R]`-linear combination of `G`, `ramanujanDeriv G`, and `∂_P G`. -/
theorem four_mul_delta_mul_pderiv_Q {G : MvPolynomial (Fin 3) ℚ} {w : ℕ} (hG : WH G w) :
    4 * Δ * pderiv 1 G =
      C (w : ℚ) * Q ^ (2 : ℕ) * G -
        R * (C (w : ℚ) * P * G - 12 * ramanujanDeriv G) +
        (R * (P ^ (2 : ℕ) + Q) - 2 * P * Q ^ (2 : ℕ)) * pderiv 0 G := by
  have hE := euler_WH hG
  have hT := twelve_mul_ramanujanDeriv_eq G
  dsimp only [Δ]
  linear_combination (P * R - Q ^ (2 : ℕ)) * hE - R * hT

theorem weight_sub_single (i : Fin 3) (d : Fin 3 →₀ ℕ) (h : 0 < d i) :
    Finsupp.weight wt (d - Finsupp.single i 1) = Finsupp.weight wt d - wt i := by
  have hadd : (d - Finsupp.single i 1) + Finsupp.single i 1 = d := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp; omega
    · simp [hij]
  have hw := congrArg (Finsupp.weight wt) hadd
  rw [map_add, Finsupp.weight_single, one_smul] at hw
  omega

theorem WH_pderiv_monomial (i : Fin 3) (d : Fin 3 →₀ ℕ) (r : ℚ) :
    WH (pderiv i (monomial d r)) (Finsupp.weight wt d - wt i) := by
  rw [pderiv_monomial]
  rcases eq_or_ne (d i) 0 with h0 | hne
  · simp [h0, WH_zero]
  · exact isWeightedHomogeneous_monomial wt _ _
      (weight_sub_single i d (Nat.pos_of_ne_zero hne))

/-- Partial differentiation `pderiv i` lowers modular weight by `wt i`. -/
theorem WH_pderiv {G : MvPolynomial (Fin 3) ℚ} {w : ℕ} (i : Fin 3) (hG : WH G w) :
    WH (pderiv i G) (w - wt i) := by
  induction hG using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp [WH_zero]
  | add p q hp hq ihp ihq =>
    rw [map_add]
    exact WH.add' ihp ihq
  | monomial d r hr =>
    rw [← hr]
    exact WH_pderiv_monomial i d r

theorem pderiv_eq_zero_of_lt_wt {G : MvPolynomial (Fin 3) ℚ} {w : ℕ} (i : Fin 3)
    (hG : WH G w) (hlt : w < wt i) : pderiv i G = 0 := by
  induction hG using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq => simp [ihp, ihq]
  | monomial d r hr =>
    rw [pderiv_monomial]
    have hdi : d i = 0 := by
      have hw := weight_wt_apply d
      rw [hr] at hw
      fin_cases i <;> simp [wt] at hlt ⊢ <;> omega
    simp [hdi]

theorem pderiv_comm (i j : Fin 3) (F : MvPolynomial (Fin 3) ℚ) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial d r =>
    simp only [pderiv_monomial]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · have hsub : d - Finsupp.single j 1 - Finsupp.single i 1 =
          d - Finsupp.single i 1 - Finsupp.single j 1 := by
        ext k
        simp only [Finsupp.tsub_apply]
        omega
      have h1 : (d - Finsupp.single j 1 : Fin 3 →₀ ℕ) i = d i := by
        simp [hij.symm]
      have h2 : (d - Finsupp.single i 1 : Fin 3 →₀ ℕ) j = d j := by
        simp [hij]
      rw [hsub, h1, h2]
      congr 1
      ring
  | add p q hp hq =>
    simp [hp, hq]

theorem wtComp_pderiv_add_wt (i : Fin 3) (n : ℕ) (F : MvPolynomial (Fin 3) ℚ) :
    wtComp n (pderiv i F) = pderiv i (wtComp (n + wt i) F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial d r =>
    have hm : WH (monomial d r) (Finsupp.weight wt d) :=
      isWeightedHomogeneous_monomial wt d r rfl
    rw [weightedHomogeneousComponent_of_mem hm]
    rcases lt_or_ge (Finsupp.weight wt d) (wt i) with hlt | hge
    · have hp0 : pderiv i (monomial d r) = 0 := pderiv_eq_zero_of_lt_wt i hm hlt
      have hne : n + wt i ≠ Finsupp.weight wt d := by omega
      rw [hp0, map_zero, ite_eq_right hne, map_zero]
    · have hDm : WH (pderiv i (monomial d r)) (Finsupp.weight wt d - wt i) :=
        WH_pderiv_monomial i d r
      rw [weightedHomogeneousComponent_of_mem hDm]
      by_cases hn : n = Finsupp.weight wt d - wt i
      · have hn' : n + wt i = Finsupp.weight wt d := by omega
        rw [ite_eq_left hn, ite_eq_left hn']
      · have hn' : n + wt i ≠ Finsupp.weight wt d := by omega
        rw [ite_eq_right hn, ite_eq_right hn', map_zero]
  | add p q hp hq =>
    simp [hp, hq]

theorem pderiv_wtComp_eq_zero_of_pderiv_eq_zero {i : Fin 3} {F : MvPolynomial (Fin 3) ℚ}
    (hF : pderiv i F = 0) (w : ℕ) : pderiv i (wtComp w F) = 0 := by
  rcases lt_or_ge w (wt i) with hlt | hge
  · exact pderiv_eq_zero_of_lt_wt i (weightedHomogeneousComponent_isWeightedHomogeneous w F) hlt
  · have hw : w = (w - wt i) + wt i := by omega
    rw [hw, ← wtComp_pderiv_add_wt, hF, map_zero]

theorem C_notMem_of_isPrime {I : Ideal (MvPolynomial (Fin 3) ℚ)} (hI : I.IsPrime)
    {c : ℚ} (hc : c ≠ 0) : (C c : MvPolynomial (Fin 3) ℚ) ∉ I := by
  intro hmem
  have hu : IsUnit (C c : MvPolynomial (Fin 3) ℚ) :=
    (Units.map C.toMonoidHom (Units.mk0 c hc)).isUnit
  exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I hmem hu)

/-- **Inductive Cramer Descent (`delta_mem_of_WH_pderiv_zero_mem`):**
If a `ramanujanDeriv`-invariant prime ideal `I` contains a nonzero `P`-free weighted-homogeneous
polynomial `G` of weight `w`, then `Δ ∈ I`. -/
theorem delta_mem_of_WH_pderiv_zero_mem
    {I : Ideal (MvPolynomial (Fin 3) ℚ)} (hI : I.IsPrime)
    (hinv : ∀ F ∈ I, ramanujanDeriv F ∈ I) :
    ∀ (w : ℕ) {G : MvPolynomial (Fin 3) ℚ},
      G ∈ I → G ≠ 0 → WH G w → pderiv 0 G = 0 → Δ ∈ I := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro G hG_mem hG_ne hG_WH hp0
    rcases eq_or_ne w 0 with rfl | hw_ne
    · exfalso
      have hGC := eq_C_of_WH_zero hG_WH
      have hc_ne : G.coeff 0 ≠ 0 := by
        intro h0
        apply hG_ne
        rw [hGC, h0, map_zero]
      exact C_notMem_of_isPrime hI hc_ne (hGC ▸ hG_mem)
    · by_cases h1 : pderiv 1 G ≠ 0
      · have hwt1 : wt 1 ≤ w := by
          by_contra hlt
          exact h1 (pderiv_eq_zero_of_lt_wt 1 hG_WH (Nat.lt_of_not_le hlt))
        have hlt1 : w - wt 1 < w := by
          have : wt 1 = 4 := rfl
          omega
        have hmem_prod : C 4 * Δ * pderiv 1 G ∈ I := by
          have hC4 : (C 4 : MvPolynomial (Fin 3) ℚ) = 4 := map_ofNat C 4
          rw [hC4, four_mul_delta_mul_pderiv_Q hG_WH, hp0, mul_zero, add_zero]
          exact Submodule.sub_mem I
            (Ideal.mul_mem_left I _ hG_mem)
            (Ideal.mul_mem_left I R
              (Submodule.sub_mem I
                (Ideal.mul_mem_left I _ hG_mem)
                (Ideal.mul_mem_left I _ (hinv G hG_mem))))
        rcases hI.mem_or_mem hmem_prod with hC4D | hp1_mem
        · rcases hI.mem_or_mem hC4D with hC4_mem | hD_mem
          · exfalso
            exact C_notMem_of_isPrime hI (by norm_num) hC4_mem
          · exact hD_mem
        · have hp01 : pderiv 0 (pderiv 1 G) = 0 := by
            rw [pderiv_comm, hp0, map_zero]
          exact ih (w - wt 1) hlt1 hp1_mem h1 (WH_pderiv 1 hG_WH) hp01
      · push Not at h1
        have h2 : pderiv 2 G ≠ 0 := by
          intro h20
          have hE := euler_WH hG_WH
          rw [hp0, h1, h20, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hE
          have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw_ne
          have hCw_ne : (C (w : ℚ) : MvPolynomial (Fin 3) ℚ) ≠ 0 := by
            simpa using hw_q
          exact hG_ne ((mul_eq_zero.mp hE).resolve_left hCw_ne)
        have hwt2 : wt 2 ≤ w := by
          by_contra hlt
          exact h2 (pderiv_eq_zero_of_lt_wt 2 hG_WH (Nat.lt_of_not_le hlt))
        have hlt2 : w - wt 2 < w := by
          have : wt 2 = 6 := rfl
          omega
        have hmem_prod : C 6 * Δ * pderiv 2 G ∈ I := by
          have hC6 : (C 6 : MvPolynomial (Fin 3) ℚ) = 6 := map_ofNat C 6
          rw [hC6, six_mul_delta_mul_pderiv_R hG_WH, hp0, mul_zero, sub_zero]
          exact Submodule.sub_mem I
            (Ideal.mul_mem_left I Q
              (Submodule.sub_mem I
                (Ideal.mul_mem_left I _ hG_mem)
                (Ideal.mul_mem_left I _ (hinv G hG_mem))))
            (Ideal.mul_mem_left I _ hG_mem)
        rcases hI.mem_or_mem hmem_prod with hC6D | hp2_mem
        · rcases hI.mem_or_mem hC6D with hC6_mem | hD_mem
          · exfalso
            exact C_notMem_of_isPrime hI (by norm_num) hC6_mem
          · exact hD_mem
        · have hp02 : pderiv 0 (pderiv 2 G) = 0 := by
            rw [pderiv_comm, hp0, map_zero]
          exact ih (w - wt 2) hlt2 hp2_mem h2 (WH_pderiv 2 hG_WH) hp02

/-- **Nesterenko 1996 Lemma 3.2 (`delta_mem_of_homogeneous_invariant_prime`):**
Every nonzero weighted-homogeneous `ramanujanDeriv`-invariant prime ideal `I` of `ℚ[P, Q, R]`
contains the modular discriminant `Δ = Q³ - R²`. -/
theorem delta_mem_of_homogeneous_invariant_prime
    {I : Ideal (MvPolynomial (Fin 3) ℚ)} (hI_ne : I ≠ ⊥) (hI : I.IsPrime)
    (hWH : IsWeightedHomogeneousIdeal I) (hinv : ∀ F ∈ I, ramanujanDeriv F ∈ I) :
    Δ ∈ I := by
  obtain ⟨G, hG_ne, hG_mem⟩ := exists_mem_QR_of_invariant_prime hI_ne hI hinv
  have hEG_ne : embedQR G ≠ 0 := embedQR_ne_zero hG_ne
  set w := wtMax (embedQR G)
  exact delta_mem_of_WH_pderiv_zero_mem hI hinv w
    (hWH (embedQR G) hG_mem w)
    (wtComp_wtMax_ne_zero hEG_ne)
    (weightedHomogeneousComponent_isWeightedHomogeneous w (embedQR G))
    (pderiv_wtComp_eq_zero_of_pderiv_eq_zero (pderiv_zero_embedQR G) w)

/-- Equivalent ideal-inclusion form of Nesterenko 1996 Lemma 3.2:
`Ideal.span {Δ} ≤ I` for every nonzero weighted-homogeneous `ramanujanDeriv`-invariant prime ideal `I`. -/
theorem span_delta_le_of_homogeneous_invariant_prime
    {I : Ideal (MvPolynomial (Fin 3) ℚ)} (hI_ne : I ≠ ⊥) (hI : I.IsPrime)
    (hWH : IsWeightedHomogeneousIdeal I) (hinv : ∀ F ∈ I, ramanujanDeriv F ∈ I) :
    Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) ≤ I :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (delta_mem_of_homogeneous_invariant_prime hI_ne hI hWH hinv))

/-- General criterion: an ideal generated by weighted-homogeneous polynomials is weighted-homogeneous. -/
theorem isWeightedHomogeneousIdeal_span {S : Set (MvPolynomial (Fin 3) ℚ)}
    (hS : ∀ g ∈ S, ∃ n : ℕ, WH g n) :
    IsWeightedHomogeneousIdeal (Ideal.span S) := by
  intro F hF
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · intro g hg w
    obtain ⟨n, hgn⟩ := hS g hg
    rw [weightedHomogeneousComponent_of_mem hgn]
    split_ifs
    · exact Ideal.subset_span hg
    · exact Submodule.zero_mem _
  · intro w; simp
  · intro x y _ _ ihx ihy w
    rw [map_add]
    exact Submodule.add_mem _ (ihx w) (ihy w)
  · intro a x _ ihx w
    rw [smul_eq_mul, wtComp_mul]
    exact Submodule.sum_mem _ (fun ij _ => Ideal.mul_mem_left _ _ (ihx ij.2))

/-- General criterion: an ideal generated by `S` is `ramanujanDeriv`-invariant if `ramanujanDeriv`
maps `S` into `Ideal.span S`. -/
theorem ideal_span_invariant_of_generators {S : Set (MvPolynomial (Fin 3) ℚ)}
    (hS : ∀ g ∈ S, ramanujanDeriv g ∈ Ideal.span S) :
    ∀ F ∈ Ideal.span S, ramanujanDeriv F ∈ Ideal.span S := by
  intro F hF
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · intro g hg; exact hS g hg
  · simp
  · intro x y _ _ ihx ihy
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  · intro a x hx ihx
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Submodule.add_mem _
      (Ideal.mul_mem_left _ a ihx)
      (Ideal.mul_mem_right (ramanujanDeriv a) _ hx)

/-- `Ideal.span {Δ}` is weighted-homogeneous. -/
theorem delta_ideal_isWeightedHomogeneous :
    IsWeightedHomogeneousIdeal (Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ))) := by
  apply isWeightedHomogeneousIdeal_span
  intro g hg
  rcases Set.mem_singleton_iff.mp hg with rfl
  exact ⟨12, WH_delta⟩

/-- In any `ramanujanDeriv`-invariant prime ideal `I` (even without homogeneity), `Q ∈ I ↔ R ∈ I`. -/
theorem Q_mem_iff_R_mem_of_invariant_prime
    {I : Ideal (MvPolynomial (Fin 3) ℚ)} (hI : I.IsPrime)
    (hinv : ∀ F ∈ I, ramanujanDeriv F ∈ I) :
    Q ∈ I ↔ R ∈ I := by
  constructor
  · intro hQ
    have hDQ : ramanujanDeriv Q ∈ I := hinv Q hQ
    have hR : R = P * Q - C 3 * ramanujanDeriv Q := by
      have h3 : (C 3 : MvPolynomial (Fin 3) ℚ) * C (1 / 3) = 1 := by
        rw [← map_mul]; norm_num
      rw [ramanujanDeriv_Q, Algebra.smul_def, ← C_eq_algebraMap, ← mul_assoc, h3, one_mul]
      ring
    rw [hR]
    exact Submodule.sub_mem I
      (Ideal.mul_mem_left I P hQ)
      (Ideal.mul_mem_left I (C 3) hDQ)
  · intro hR
    have hDR : ramanujanDeriv R ∈ I := hinv R hR
    have hQ2 : Q ^ (2 : ℕ) = P * R - C 2 * ramanujanDeriv R := by
      have h2 : (C 2 : MvPolynomial (Fin 3) ℚ) * C (1 / 2) = 1 := by
        rw [← map_mul]; norm_num
      rw [ramanujanDeriv_R, Algebra.smul_def, ← C_eq_algebraMap, ← mul_assoc, h2, one_mul]
      ring
    have hQ2_mem : Q ^ (2 : ℕ) ∈ I := by
      rw [hQ2]
      exact Submodule.sub_mem I
        (Ideal.mul_mem_left I P hR)
        (Ideal.mul_mem_left I (C 2) hDR)
    exact hI.mem_of_pow_mem 2 hQ2_mem

/-- The height-2 degenerate modular locus ideal `qrIdeal = Ideal.span {Q, R}` in `ℚ[P, Q, R]`. -/
noncomputable def qrIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span ({Q, R} : Set (MvPolynomial (Fin 3) ℚ))

theorem Q_mem_qrIdeal : Q ∈ qrIdeal :=
  Ideal.subset_span (by simp)

theorem R_mem_qrIdeal : R ∈ qrIdeal :=
  Ideal.subset_span (by simp)

theorem delta_mem_qrIdeal : Δ ∈ qrIdeal := by
  have h : Δ = Q ^ (2 : ℕ) * Q - R * R := by
    dsimp only [Δ]; ring
  rw [h]
  exact Submodule.sub_mem _
    (Ideal.mul_mem_left _ _ Q_mem_qrIdeal)
    (Ideal.mul_mem_left _ _ R_mem_qrIdeal)

theorem qrIdeal_ne_bot : qrIdeal ≠ ⊥ := by
  intro hbot
  have hmem := delta_mem_qrIdeal
  rw [hbot, Submodule.mem_bot] at hmem
  exact delta_ne_zero hmem

theorem qrIdeal_isWeightedHomogeneous : IsWeightedHomogeneousIdeal qrIdeal := by
  apply isWeightedHomogeneousIdeal_span
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg'
  · exact ⟨4, WH_Q⟩
  · rcases Set.mem_singleton_iff.mp hg' with rfl
    exact ⟨6, WH_R⟩

theorem qrIdeal_invariant : ∀ F ∈ qrIdeal, ramanujanDeriv F ∈ qrIdeal := by
  apply ideal_span_invariant_of_generators
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg'
  · rw [ramanujanDeriv_Q, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _
      (Submodule.sub_mem _ (Ideal.mul_mem_left _ P Q_mem_qrIdeal) R_mem_qrIdeal)
  · rcases Set.mem_singleton_iff.mp hg' with rfl
    rw [ramanujanDeriv_R, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _
      (Submodule.sub_mem _
        (Ideal.mul_mem_left _ P R_mem_qrIdeal)
        ( by rw [sq]; exact Ideal.mul_mem_left _ Q Q_mem_qrIdeal))

/-- Specialization `(P, Q, R) ↦ (X, 0, 0) ∈ ℚ[X]` with kernel `qrIdeal = Ideal.span {Q, R}`. -/
noncomputable def evalP : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
  aeval ![Polynomial.X, 0, 0]

theorem sub_aeval_evalP_mem (F : MvPolynomial (Fin 3) ℚ) :
    F - Polynomial.aeval P (evalP F) ∈ qrIdeal := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [evalP]
  | add f g ihf ihg =>
    have h : (f + g) - Polynomial.aeval P (evalP (f + g)) =
        (f - Polynomial.aeval P (evalP f)) + (g - Polynomial.aeval P (evalP g)) := by
      simp only [map_add]; ring
    rw [h]
    exact Submodule.add_mem _ ihf ihg
  | mul_X f i ihf =>
    fin_cases i
    · have hX : evalP (X 0) = Polynomial.X := by simp [evalP]
      have h : f * X 0 - Polynomial.aeval P (evalP (f * X 0)) =
          P * (f - Polynomial.aeval P (evalP f)) := by
        simp only [map_mul, hX, Polynomial.aeval_X, P]; ring
      simp only [Fin.zero_eta]
      rw [h]
      exact Ideal.mul_mem_left _ P ihf
    · have hX : evalP (X 1) = 0 := by simp [evalP]
      simp only [Fin.mk_one, map_mul, hX, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ f Q_mem_qrIdeal
    · have hX : evalP (X 2) = 0 := by simp [evalP]
      simp only [Fin.reduceFinMk, map_mul, hX, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ f R_mem_qrIdeal

theorem ker_evalP_eq_qrIdeal :
    RingHom.ker evalP.toRingHom = qrIdeal := by
  ext F
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  constructor
  · intro hF
    have hmem := sub_aeval_evalP_mem F
    rwa [hF, map_zero, sub_zero] at hmem
  · intro hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · simp [evalP, Q]
      · rcases Set.mem_singleton_iff.mp hx' with rfl
        simp [evalP, R]
    · simp
    · intro x y _ _ ihx ihy; simp [ihx, ihy]
    · intro a x _ ihx; simp [ihx]

theorem qrIdeal_isPrime : qrIdeal.IsPrime := by
  rw [← ker_evalP_eq_qrIdeal]
  exact RingHom.ker_isPrime _

/-- Rational normal cuspidal curve parametrization `(P, Q, R) ↦ (X, X², X³) ∈ ℚ[X]` with
kernel `cuspCurveIdeal = Ideal.span {Q - P², R - P³}`. -/
noncomputable def cuspCurveParam : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
  aeval ![Polynomial.X, Polynomial.X ^ (2 : ℕ), Polynomial.X ^ (3 : ℕ)]

/-- Endomorphism `(P, Q, R) ↦ (P, P², P³)` of `ℚ[P, Q, R]`. -/
noncomputable def cuspCurveProj : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  aeval ![P, P ^ (2 : ℕ), P ^ (3 : ℕ)]

theorem aeval_P_cuspCurveParam (F : MvPolynomial (Fin 3) ℚ) :
    Polynomial.aeval P (cuspCurveParam F) = cuspCurveProj F := by
  have hcomp : (Polynomial.aeval P).comp cuspCurveParam = cuspCurveProj := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [cuspCurveParam, cuspCurveProj, P]
  exact AlgHom.congr_fun hcomp F

theorem sub_cuspCurveProj_mem (F : MvPolynomial (Fin 3) ℚ) :
    F - cuspCurveProj F ∈ cuspCurveIdeal := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [cuspCurveProj]
  | add f g ihf ihg =>
    have h : (f + g) - cuspCurveProj (f + g) =
        (f - cuspCurveProj f) + (g - cuspCurveProj g) := by
      simp only [map_add]; ring
    rw [h]
    exact Submodule.add_mem _ ihf ihg
  | mul_X f i ihf =>
    fin_cases i
    · have h : f * X 0 - cuspCurveProj (f * X 0) =
          P * (f - cuspCurveProj f) := by
        have hX : cuspCurveProj (X 0) = P := by simp [cuspCurveProj]
        simp only [map_mul, hX, P]; ring
      simp only [Fin.zero_eta]
      rw [h]
      exact Ideal.mul_mem_left _ P ihf
    · have h : f * X 1 - cuspCurveProj (f * X 1) =
          f * (Q - P ^ (2 : ℕ)) + P ^ (2 : ℕ) * (f - cuspCurveProj f) := by
        have hX : cuspCurveProj (X 1) = P ^ (2 : ℕ) := by simp [cuspCurveProj]
        simp only [map_mul, hX, Q]; ring
      simp only [Fin.mk_one]
      rw [h]
      exact Submodule.add_mem _
        (Ideal.mul_mem_left _ f Q_sub_P_sq_mem_cuspCurveIdeal)
        (Ideal.mul_mem_left _ _ ihf)
    · have h : f * X 2 - cuspCurveProj (f * X 2) =
          f * (R - P ^ (3 : ℕ)) + P ^ (3 : ℕ) * (f - cuspCurveProj f) := by
        have hX : cuspCurveProj (X 2) = P ^ (3 : ℕ) := by simp [cuspCurveProj]
        simp only [map_mul, hX, R]; ring
      simp only [Fin.reduceFinMk]
      rw [h]
      exact Submodule.add_mem _
        (Ideal.mul_mem_left _ f R_sub_P_cube_mem_cuspCurveIdeal)
        (Ideal.mul_mem_left _ _ ihf)

theorem ker_cuspCurveParam_eq_cuspCurveIdeal :
    RingHom.ker cuspCurveParam.toRingHom = cuspCurveIdeal := by
  ext F
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  constructor
  · intro hF
    have hmem := sub_cuspCurveProj_mem F
    rw [← aeval_P_cuspCurveParam, hF, map_zero, sub_zero] at hmem
    exact hmem
  · intro hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · simp [cuspCurveParam, P, Q]
      · rcases Set.mem_singleton_iff.mp hx' with rfl
        simp [cuspCurveParam, P, R]
    · simp
    · intro x y _ _ ihx ihy; simp [ihx, ihy]
    · intro a x _ ihx; simp [ihx]

theorem cuspCurveIdeal_isPrime : cuspCurveIdeal.IsPrime := by
  rw [← ker_cuspCurveParam_eq_cuspCurveIdeal]
  exact RingHom.ker_isPrime _

theorem cuspCurveIdeal_isWeightedHomogeneous :
    IsWeightedHomogeneousIdeal cuspCurveIdeal := by
  apply isWeightedHomogeneousIdeal_span
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg'
  · exact ⟨4, WH.sub' WH_Q (by simpa using WH_P.pow 2)⟩
  · rcases Set.mem_singleton_iff.mp hg' with rfl
    exact ⟨6, WH.sub' WH_R (by simpa using WH_P.pow 3)⟩

/-- The height-3 homogeneous maximal ideal `maxOriginIdeal = Ideal.span {P, Q, R}` at the origin. -/
noncomputable def maxOriginIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span ({P, Q, R} : Set (MvPolynomial (Fin 3) ℚ))

theorem P_mem_maxOriginIdeal : P ∈ maxOriginIdeal :=
  Ideal.subset_span (by simp)

theorem Q_mem_maxOriginIdeal : Q ∈ maxOriginIdeal :=
  Ideal.subset_span (by simp)

theorem R_mem_maxOriginIdeal : R ∈ maxOriginIdeal :=
  Ideal.subset_span (by simp)

theorem delta_mem_maxOriginIdeal : Δ ∈ maxOriginIdeal := by
  have h : Δ = Q ^ (2 : ℕ) * Q - R * R := by
    dsimp only [Δ]; ring
  rw [h]
  exact Submodule.sub_mem _
    (Ideal.mul_mem_left _ _ Q_mem_maxOriginIdeal)
    (Ideal.mul_mem_left _ _ R_mem_maxOriginIdeal)

theorem maxOriginIdeal_isWeightedHomogeneous :
    IsWeightedHomogeneousIdeal maxOriginIdeal := by
  apply isWeightedHomogeneousIdeal_span
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg'
  · exact ⟨2, WH_P⟩
  · rcases Set.mem_insert_iff.mp hg' with rfl | hg''
    · exact ⟨4, WH_Q⟩
    · rcases Set.mem_singleton_iff.mp hg'' with rfl
      exact ⟨6, WH_R⟩

theorem maxOriginIdeal_invariant :
    ∀ F ∈ maxOriginIdeal, ramanujanDeriv F ∈ maxOriginIdeal := by
  apply ideal_span_invariant_of_generators
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg'
  · rw [ramanujanDeriv_P, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _
      (Submodule.sub_mem _
        (by rw [sq]; exact Ideal.mul_mem_left _ P P_mem_maxOriginIdeal)
        Q_mem_maxOriginIdeal)
  · rcases Set.mem_insert_iff.mp hg' with rfl | hg''
    · rw [ramanujanDeriv_Q, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _
        (Submodule.sub_mem _ (Ideal.mul_mem_left _ P Q_mem_maxOriginIdeal) R_mem_maxOriginIdeal)
    · rcases Set.mem_singleton_iff.mp hg'' with rfl
      rw [ramanujanDeriv_R, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _
        (Submodule.sub_mem _
          (Ideal.mul_mem_left _ P R_mem_maxOriginIdeal)
          (by rw [sq]; exact Ideal.mul_mem_left _ Q Q_mem_maxOriginIdeal))

/-- Evaluation `(P, Q, R) ↦ (0, 0, 0) ∈ ℚ` with kernel `maxOriginIdeal = Ideal.span {P, Q, R}`. -/
noncomputable def originEval : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] ℚ :=
  aeval ![0, 0, 0]

theorem sub_C_originEval_mem (F : MvPolynomial (Fin 3) ℚ) :
    F - C (originEval F) ∈ maxOriginIdeal := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [originEval]
  | add f g ihf ihg =>
    have h : (f + g) - C (originEval (f + g)) =
        (f - C (originEval f)) + (g - C (originEval g)) := by
      simp only [map_add]; ring
    rw [h]
    exact Submodule.add_mem _ ihf ihg
  | mul_X f i ihf =>
    fin_cases i
    · have hX : originEval (X 0) = 0 := by simp [originEval]
      simp only [Fin.zero_eta, map_mul, hX, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ f P_mem_maxOriginIdeal
    · have hX : originEval (X 1) = 0 := by simp [originEval]
      simp only [Fin.mk_one, map_mul, hX, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ f Q_mem_maxOriginIdeal
    · have hX : originEval (X 2) = 0 := by simp [originEval]
      simp only [Fin.reduceFinMk, map_mul, hX, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ f R_mem_maxOriginIdeal

theorem ker_originEval_eq_maxOriginIdeal :
    RingHom.ker originEval.toRingHom = maxOriginIdeal := by
  ext F
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  constructor
  · intro hF
    have hmem := sub_C_originEval_mem F
    rwa [hF, map_zero, sub_zero] at hmem
  · intro hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · simp [originEval, P]
      · rcases Set.mem_insert_iff.mp hx' with rfl | hx''
        · simp [originEval, Q]
        · rcases Set.mem_singleton_iff.mp hx'' with rfl
          simp [originEval, R]
    · simp
    · intro x y _ _ ihx ihy; simp [ihx, ihy]
    · intro a x _ ihx; simp [ihx]

theorem maxOriginIdeal_isPrime : maxOriginIdeal.IsPrime := by
  rw [← ker_originEval_eq_maxOriginIdeal]
  exact RingHom.ker_isPrime _

/-! ## Part 3. Cuspidal Rational First Integral `(u - t)² / t` & Infinite Non-Homogeneous
Height-2 Invariant Prime Family (`O3` Witnesses) -/

/-- **Cuspidal Rational First Integral (`cusp_first_integral_bilinear`):**
On `(ℚ[u, t], cuspDeriv)`, `(u - t)²` and `t` satisfy the exact Wronskian/logarithmic-derivative
identity `t * cuspDeriv ((u - t)²) = (u - t)² * cuspDeriv t`, certifying that `(u - t)² / t`
is a rational first integral of `cuspDeriv` on `{Δ = 0}`. -/
theorem cusp_first_integral_bilinear :
    t * cuspDeriv ((u - t) ^ (2 : ℕ)) = (u - t) ^ (2 : ℕ) * cuspDeriv t := by
  have hC6 : (C ((1 : ℚ) / 6) : MvPolynomial (Fin 2) ℚ) = 2 * C (1 / 12) := by
    rw [← map_ofNat C, ← map_mul]; norm_num
  have hsq : (u - t) ^ (2 : ℕ) = (u - t) * (u - t) := sq (u - t)
  rw [hsq, Derivation.leibniz, o3_cuspDeriv_u_sub_t.1, cuspDeriv_t, ← hsq]
  simp only [smul_eq_mul, Algebra.smul_def, ← C_eq_algebraMap, hC6]
  ring

/-- The derivation `((1/12) X²) d/dX` on `ℚ[X]` governing the cuspidal first-integral level curves. -/
noncomputable def cuspOrbitDeriv : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ) :=
  (Polynomial.C ((1 : ℚ) / 12) * Polynomial.X ^ (2 : ℕ)) • Polynomial.derivative'

theorem cuspOrbitDeriv_apply (p : Polynomial ℚ) :
    cuspOrbitDeriv p =
      Polynomial.C ((1 : ℚ) / 12) * Polynomial.X ^ (2 : ℕ) * p.derivative :=
  rfl

/-- Level-curve parametrization `cuspOrbitParam c : ℚ[P, Q, R] →ₐ[ℚ] ℚ[X]` of the cuspidal
first-integral level surface `(u - t)² = c t` (`u = X + X² / c`, `t = X² / c`):
`P ↦ X + c⁻¹ X²`, `Q ↦ c⁻² X⁴`, `R ↦ c⁻³ X⁶`. -/
noncomputable def cuspOrbitParam (c : ℚ) : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
  aeval ![Polynomial.X + Polynomial.C (1 / c) * Polynomial.X ^ (2 : ℕ),
    Polynomial.C (1 / c ^ (2 : ℕ)) * Polynomial.X ^ (4 : ℕ),
    Polynomial.C (1 / c ^ (3 : ℕ)) * Polynomial.X ^ (6 : ℕ)]

theorem cuspOrbitParam_C (c a : ℚ) :
    cuspOrbitParam c (C a) = Polynomial.C a := by
  simp [cuspOrbitParam]

theorem cuspOrbitParam_P (c : ℚ) :
    cuspOrbitParam c P = Polynomial.X + Polynomial.C (1 / c) * Polynomial.X ^ (2 : ℕ) := by
  simp [cuspOrbitParam, P]

theorem cuspOrbitParam_Q (c : ℚ) :
    cuspOrbitParam c Q = Polynomial.C (1 / c ^ (2 : ℕ)) * Polynomial.X ^ (4 : ℕ) := by
  simp [cuspOrbitParam, Q]

theorem cuspOrbitParam_R (c : ℚ) :
    cuspOrbitParam c R = Polynomial.C (1 / c ^ (3 : ℕ)) * Polynomial.X ^ (6 : ℕ) := by
  simp [cuspOrbitParam, R]

/-- **Cuspidal Level-Curve Intertwining (`cuspOrbitParam_intertwine`):**
For every `c : ℚ`, `cuspOrbitParam c` intertwines `ramanujanDeriv` on `ℚ[P, Q, R]` with
`cuspOrbitDeriv = ((1/12) X²) d/dX` on `ℚ[X]`. -/
theorem cuspOrbitParam_intertwine (c : ℚ) (F : MvPolynomial (Fin 3) ℚ) :
    cuspOrbitParam c (ramanujanDeriv F) = cuspOrbitDeriv (cuspOrbitParam c F) := by
  have hC3 : (Polynomial.C ((1 : ℚ) / 3) : Polynomial ℚ) = 4 * Polynomial.C (1 / 12) := by
    rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
  have hC2 : (Polynomial.C ((1 : ℚ) / 2) : Polynomial ℚ) = 6 * Polynomial.C (1 / 12) := by
    rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
  have hc2 : Polynomial.C (1 / c ^ (2 : ℕ)) = Polynomial.C (1 / c) ^ (2 : ℕ) := by
    rw [← Polynomial.C_pow]; congr 1; ring
  have hc3 : Polynomial.C (1 / c ^ (3 : ℕ)) = Polynomial.C (1 / c) ^ (3 : ℕ) := by
    rw [← Polynomial.C_pow]; congr 1; ring
  symm
  refine intertwine (cuspOrbitParam c) cuspOrbitDeriv (fun i => ?_) F
  fin_cases i
  · show cuspOrbitDeriv (cuspOrbitParam c P) = cuspOrbitParam c (ramanujanDeriv P)
    rw [ramanujanDeriv_P, map_smul, map_sub, map_pow, cuspOrbitParam_P, cuspOrbitParam_Q,
      cuspOrbitDeriv_apply, Polynomial.smul_eq_C_mul]
    simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X_pow, zero_mul, zero_add,
      Nat.cast_ofNat, map_ofNat]
    rw [hc2]
    ring
  · show cuspOrbitDeriv (cuspOrbitParam c Q) = cuspOrbitParam c (ramanujanDeriv Q)
    rw [ramanujanDeriv_Q, map_smul, map_sub, map_mul, cuspOrbitParam_P, cuspOrbitParam_Q,
      cuspOrbitParam_R, cuspOrbitDeriv_apply, Polynomial.smul_eq_C_mul]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X_pow,
      zero_mul, zero_add, Nat.cast_ofNat, map_ofNat]
    rw [hc2, hc3, hC3]
    ring
  · show cuspOrbitDeriv (cuspOrbitParam c R) = cuspOrbitParam c (ramanujanDeriv R)
    rw [ramanujanDeriv_R, map_smul, map_sub, map_mul, map_pow, cuspOrbitParam_P, cuspOrbitParam_Q,
      cuspOrbitParam_R, cuspOrbitDeriv_apply, Polynomial.smul_eq_C_mul]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X_pow,
      zero_mul, zero_add, Nat.cast_ofNat, map_ofNat]
    rw [hc2, hc3, hC2]
    ring

/-- The prime ideal `cuspOrbitIdeal c = RingHom.ker (cuspOrbitParam c).toRingHom` of the
cuspidal first-integral level curve `(u - t)² = c t`. -/
noncomputable def cuspOrbitIdeal (c : ℚ) : Ideal (MvPolynomial (Fin 3) ℚ) :=
  RingHom.ker (cuspOrbitParam c).toRingHom

theorem mem_cuspOrbitIdeal_iff (c : ℚ) (F : MvPolynomial (Fin 3) ℚ) :
    F ∈ cuspOrbitIdeal c ↔ cuspOrbitParam c F = 0 :=
  Iff.rfl

theorem cuspOrbitIdeal_isPrime (c : ℚ) : (cuspOrbitIdeal c).IsPrime :=
  RingHom.ker_isPrime _

theorem cuspOrbitIdeal_invariant (c : ℚ) :
    ∀ F ∈ cuspOrbitIdeal c, ramanujanDeriv F ∈ cuspOrbitIdeal c := by
  intro F hF
  rw [mem_cuspOrbitIdeal_iff] at hF ⊢
  rw [cuspOrbitParam_intertwine, hF, map_zero]

theorem delta_mem_cuspOrbitIdeal (c : ℚ) : Δ ∈ cuspOrbitIdeal c := by
  have hc2 : Polynomial.C (1 / c ^ (2 : ℕ)) = Polynomial.C (1 / c) ^ (2 : ℕ) := by
    rw [← Polynomial.C_pow]; congr 1; ring
  have hc3 : Polynomial.C (1 / c ^ (3 : ℕ)) = Polynomial.C (1 / c) ^ (3 : ℕ) := by
    rw [← Polynomial.C_pow]; congr 1; ring
  rw [mem_cuspOrbitIdeal_iff]
  dsimp only [Δ]
  rw [map_sub, map_pow, map_pow, cuspOrbitParam_Q, cuspOrbitParam_R, hc2, hc3]
  ring

theorem cuspOrbitIdeal_ne_bot (c : ℚ) : cuspOrbitIdeal c ≠ ⊥ := by
  intro hbot
  have hmem := delta_mem_cuspOrbitIdeal c
  rw [hbot, Submodule.mem_bot] at hmem
  exact delta_ne_zero hmem

/-- The inhomogeneous polynomial `(P * Q - R)² - C c * Q * R` (combining weight `12` and weight `10`)
cutting out the level curve `(u - t)² = c t` on `{Δ = 0}`. -/
noncomputable def cuspFirstIntegralRel (c : ℚ) : MvPolynomial (Fin 3) ℚ :=
  (P * Q - R) ^ (2 : ℕ) - C c * Q * R

/-- The quartic inhomogeneous level relation `(P * Q - R)⁴ - C (c²) * Q⁵` (combining weight `24`
and weight `20`) in `ℚ[P, Q]` modulo `R`. -/
noncomputable def cuspFirstIntegralQuartic (c : ℚ) : MvPolynomial (Fin 3) ℚ :=
  (P * Q - R) ^ (4 : ℕ) - C (c ^ (2 : ℕ)) * Q ^ (5 : ℕ)

theorem cuspFirstIntegralRel_mem_cuspOrbitIdeal {c : ℚ} (hc : c ≠ 0) :
    cuspFirstIntegralRel c ∈ cuspOrbitIdeal c := by
  have hc_inv : Polynomial.C c * Polynomial.C (1 / c) = 1 := by
    rw [← Polynomial.C_mul, mul_one_div_cancel hc, Polynomial.C_1]
  have hc2 : Polynomial.C (1 / c ^ (2 : ℕ)) = Polynomial.C (1 / c) ^ (2 : ℕ) := by
    rw [← Polynomial.C_pow]; congr 1; ring
  have hc3 : Polynomial.C (1 / c ^ (3 : ℕ)) = Polynomial.C (1 / c) ^ (3 : ℕ) := by
    rw [← Polynomial.C_pow]; congr 1; ring
  rw [mem_cuspOrbitIdeal_iff, cuspFirstIntegralRel]
  simp only [map_sub, map_pow, map_mul, cuspOrbitParam_C,
    cuspOrbitParam_P, cuspOrbitParam_Q, cuspOrbitParam_R, hc2, hc3]
  linear_combination
    -(Polynomial.C (1 / c) ^ (4 : ℕ) * Polynomial.X ^ (10 : ℕ)) * hc_inv

theorem cuspFirstIntegralQuartic_mem_cuspOrbitIdeal {c : ℚ} (hc : c ≠ 0) :
    cuspFirstIntegralQuartic c ∈ cuspOrbitIdeal c := by
  have hdecomp : cuspFirstIntegralQuartic c =
      ((P * Q - R) ^ (2 : ℕ) + C c * Q * R) * cuspFirstIntegralRel c -
        C (c ^ (2 : ℕ)) * Q ^ (2 : ℕ) * Δ := by
    dsimp only [cuspFirstIntegralQuartic, cuspFirstIntegralRel, Δ]
    simp only [map_pow]
    ring
  rw [hdecomp]
  exact Submodule.sub_mem _
    (Ideal.mul_mem_left _ _ (cuspFirstIntegralRel_mem_cuspOrbitIdeal hc))
    (Ideal.mul_mem_left _ _ (delta_mem_cuspOrbitIdeal c))

theorem QR_notMem_cuspOrbitIdeal {c : ℚ} (hc : c ≠ 0) :
    Q * R ∉ cuspOrbitIdeal c := by
  rw [mem_cuspOrbitIdeal_iff, map_mul, cuspOrbitParam_Q, cuspOrbitParam_R]
  intro h0
  have hev := congrArg (Polynomial.eval 1) h0
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_zero, one_pow, mul_one] at hev
  have hne : (1 / c ^ (2 : ℕ)) * (1 / c ^ (3 : ℕ)) ≠ 0 := by
    positivity
  exact hne hev

theorem C_mul_QR_notMem_cuspOrbitIdeal {c a : ℚ} (hc : c ≠ 0) (ha : a ≠ 0) :
    C a * (Q * R) ∉ cuspOrbitIdeal c := by
  intro hmem
  rcases (cuspOrbitIdeal_isPrime c).mem_or_mem hmem with hCa | hQR
  · rw [mem_cuspOrbitIdeal_iff] at hCa
    have hev := congrArg (Polynomial.eval 0) hCa
    simp [cuspOrbitParam] at hev
    exact ha hev
  · exact QR_notMem_cuspOrbitIdeal hc hQR

theorem wtComp_ten_cuspFirstIntegralRel (c : ℚ) :
    wtComp 10 (cuspFirstIntegralRel c) = -(C c * (Q * R)) := by
  have h12 : WH ((P * Q - R) ^ (2 : ℕ)) 12 := by
    have h6 : WH (P * Q - R) 6 := WH.sub' (WH.mul' WH_P WH_Q rfl) WH_R
    simpa using h6.pow 2
  have h10 : WH (C c * Q * R) 10 := by
    have hC : WH (C c) 0 := isWeightedHomogeneous_C wt c
    exact WH.mul' (WH.mul' hC WH_Q rfl) WH_R rfl
  rw [cuspFirstIntegralRel, map_sub,
    h12.weightedHomogeneousComponent_ne 10 (by omega),
    weightedHomogeneousComponent_of_mem h10, ite_eq_left rfl, zero_sub, mul_assoc]

/-- **`O3` Witness 1 (`o3_cuspOrbitIdeal_not_homogeneous`):**
For every `c ≠ 0`, `cuspOrbitIdeal c` is a nonzero `ramanujanDeriv`-invariant prime ideal containing
`Δ` that is **not** weighted-homogeneous (its element `(P * Q - R)² - C c * Q * R` has weight-`10`
component `-C c * Q * R ∉ cuspOrbitIdeal c`). -/
theorem o3_cuspOrbitIdeal_not_homogeneous {c : ℚ} (hc : c ≠ 0) :
    ¬ IsWeightedHomogeneousIdeal (cuspOrbitIdeal c) := by
  intro hWH
  have hmem := hWH (cuspFirstIntegralRel c) (cuspFirstIntegralRel_mem_cuspOrbitIdeal hc) 10
  rw [wtComp_ten_cuspFirstIntegralRel, Submodule.neg_mem_iff] at hmem
  exact C_mul_QR_notMem_cuspOrbitIdeal hc hc hmem

/-- **`O3` Witness 2a (`o3_cuspOrbitIdeal_injective`):**
For any nonzero `c₁ ≠ c₂` in `ℚ`, the non-homogeneous `ramanujanDeriv`-invariant prime ideals
`cuspOrbitIdeal c₁` and `cuspOrbitIdeal c₂` are distinct. -/
theorem o3_cuspOrbitIdeal_injective {c₁ c₂ : ℚ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hne : c₁ ≠ c₂) : cuspOrbitIdeal c₁ ≠ cuspOrbitIdeal c₂ := by
  intro heq
  have h1 := cuspFirstIntegralRel_mem_cuspOrbitIdeal hc₁
  have h2 : cuspFirstIntegralRel c₂ ∈ cuspOrbitIdeal c₁ :=
    heq ▸ cuspFirstIntegralRel_mem_cuspOrbitIdeal hc₂
  have hdiff : C (c₂ - c₁) * (Q * R) ∈ cuspOrbitIdeal c₁ := by
    have h : C (c₂ - c₁) * (Q * R) = cuspFirstIntegralRel c₁ - cuspFirstIntegralRel c₂ := by
      dsimp only [cuspFirstIntegralRel]
      simp only [map_sub]
      ring
    rw [h]
    exact Submodule.sub_mem _ h1 h2
  exact C_mul_QR_notMem_cuspOrbitIdeal hc₁ (sub_ne_zero.mpr hne.symm) hdiff

/-- **`O3` Witness 2b (`o3_infinite_nonhomogeneous_invariant_primes`):**
Whenever `c₁, c₂ ≠ 0` satisfy `c₁² ≠ c₂²`, `cuspOrbitIdeal c₁ ≠ cuspOrbitIdeal c₂`, providing an
infinite family of pairwise distinct non-homogeneous `ramanujanDeriv`-invariant prime ideals. -/
theorem o3_infinite_nonhomogeneous_invariant_primes {c₁ c₂ : ℚ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hsq : c₁ ^ (2 : ℕ) ≠ c₂ ^ (2 : ℕ)) :
    cuspOrbitIdeal c₁ ≠ cuspOrbitIdeal c₂ :=
  o3_cuspOrbitIdeal_injective hc₁ hc₂ (fun h => hsq (by rw [h]))

/-- **`O3` Witness 2c (`o3_cuspOrbitIdeal_ne_span_delta`):**
For every `c ≠ 0`, `cuspOrbitIdeal c` strictly contains `Ideal.span {Δ}`. -/
theorem o3_cuspOrbitIdeal_ne_span_delta {c : ℚ} (hc : c ≠ 0) :
    cuspOrbitIdeal c ≠ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) := by
  intro heq
  have hmem : cuspFirstIntegralRel c ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) :=
    heq ▸ cuspFirstIntegralRel_mem_cuspOrbitIdeal hc
  have hev := eval_ones_eq_zero_of_mem_delta_ideal hmem
  simp [cuspFirstIntegralRel, P, Q, R] at hev
  exact hc hev

theorem qrIdeal_ne_span_delta :
    qrIdeal ≠ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) := by
  intro heq
  have hmem : Q ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) :=
    heq ▸ Q_mem_qrIdeal
  have hev := eval_ones_eq_zero_of_mem_delta_ideal hmem
  simp [Q] at hev

theorem qrIdeal_ne_cuspCurveIdeal :
    qrIdeal ≠ cuspCurveIdeal := by
  intro heq
  have hmem : Q ∈ RingHom.ker cuspCurveParam.toRingHom := by
    rw [ker_cuspCurveParam_eq_cuspCurveIdeal, ← heq]
    exact Q_mem_qrIdeal
  rw [RingHom.mem_ker] at hmem
  have hev := congrArg (Polynomial.eval 1) hmem
  simp [cuspCurveParam, Q] at hev

theorem qrIdeal_ne_maxOriginIdeal :
    qrIdeal ≠ maxOriginIdeal := by
  intro heq
  have hmem : P ∈ RingHom.ker evalP.toRingHom := by
    rw [ker_evalP_eq_qrIdeal, heq]
    exact P_mem_maxOriginIdeal
  rw [RingHom.mem_ker] at hmem
  have hev := congrArg (Polynomial.eval 1) hmem
  simp [evalP, P] at hev

/-- **`O3` Witness 3 (`o3_QR_ideal_homogeneous_invariant_prime`):**
`qrIdeal = Ideal.span {Q, R}` is a nonzero weighted-homogeneous `ramanujanDeriv`-invariant prime
ideal containing `Δ`, strictly distinct from `Ideal.span {Δ}`, `cuspCurveIdeal = Ideal.span {Q - P², R - P³}`,
and `maxOriginIdeal = Ideal.span {P, Q, R}`. -/
theorem o3_QR_ideal_homogeneous_invariant_prime :
    qrIdeal.IsPrime ∧
      qrIdeal ≠ ⊥ ∧
      IsWeightedHomogeneousIdeal qrIdeal ∧
      (∀ F ∈ qrIdeal, ramanujanDeriv F ∈ qrIdeal) ∧
      Δ ∈ qrIdeal ∧
      qrIdeal ≠ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) ∧
      qrIdeal ≠ cuspCurveIdeal ∧
      qrIdeal ≠ maxOriginIdeal :=
  ⟨qrIdeal_isPrime, qrIdeal_ne_bot, qrIdeal_isWeightedHomogeneous, qrIdeal_invariant,
    delta_mem_qrIdeal, qrIdeal_ne_span_delta, qrIdeal_ne_cuspCurveIdeal,
    qrIdeal_ne_maxOriginIdeal⟩

end PiTower.RamanujanHomogeneousInvariantPrimes
