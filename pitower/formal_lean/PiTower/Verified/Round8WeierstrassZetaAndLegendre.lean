import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import PiTower.Verified.Round8SchneiderEllipticFoundation

/-
Simple lattice zeros of `ellipticTheta L`, construction of the Weierstrass zeta function
`weierstrassZeta L`, quasi-periods `weierstrassEta1 L` and `weierstrassEta2 L`, Legendre's
relation, and entire order-2 pole-clearing via `ellipticZetaPsi L`.
-/

namespace PiTower.Round8WeierstrassZetaAndLegendre

open Complex Filter Topology
open PiTower.Round8SchneiderEllipticFoundation
  (ellipticTau ellipticTau_im_pos ellipticTheta differentiable_ellipticTheta analyticAt_ellipticTheta
   omega1_ne_zero int_comb_mem_lattice ellipticTheta_lattice_zero ellipticTheta_zero
   exists_ellipticTheta_ne_zero ellipticTheta_add_int_comb ellipticTheta_add_omega1
   ellipticThetaMultiplier differentiable_ellipticThetaMultiplier
   jacobiTheta2_add_int jacobiTheta2_add_int_mul_tau ellipticTheta_and_ellipticPsi_growth)

noncomputable section

/-- Head-tail splitting of a convergent product of factors `1 + u n` in `ℂ`. -/
theorem tprod_one_add_eq_zero_mul {u : ℕ → ℂ} (hu : Summable fun n => ‖u n‖) :
    (∏' n : ℕ, (1 + u n)) = (1 + u 0) * ∏' n : ℕ, (1 + u (n + 1)) := by
  have hu1 : Summable (fun n : ℕ => ‖u (n + 1)‖) := (summable_nat_add_iff 1).mpr hu
  exact tprod_eq_zero_mul' (multipliable_one_add_of_summable hu1)

/-- A convergent product of factors `1 + u n` in `ℂ` vanishes exactly when one factor does. -/
theorem tprod_one_add_eq_zero_iff {u : ℕ → ℂ} (hu : Summable fun n => ‖u n‖) :
    (∏' n : ℕ, (1 + u n)) = 0 ↔ ∃ n : ℕ, 1 + u n = 0 := by
  constructor
  · intro h0
    by_contra hnone
    have hfn : ∀ n : ℕ, 1 + u n ≠ 0 := fun n hn => hnone ⟨n, hn⟩
    have hu_c : Summable u := Summable.of_norm_bounded hu (fun _ => le_rfl)
    have hlog : Summable (fun n : ℕ => Complex.log (1 + u n)) :=
      Complex.summable_log_one_add_of_summable hu_c
    have hexp := Complex.cexp_tsum_eq_tprod hfn hlog
    exact Complex.exp_ne_zero _ (hexp.trans h0)
  · rintro ⟨n₀, hn₀⟩
    have hshift : Summable (fun n : ℕ => ‖u (n + (n₀ + 1))‖) :=
      (summable_nat_add_iff (n₀ + 1)).mpr hu
    have hmul := Multipliable.prod_mul_tprod_nat_mul' (f := fun m : ℕ => 1 + u m) (k := n₀ + 1)
      (multipliable_one_add_of_summable hshift)
    rw [← hmul]
    have hfin0 : (∏ i ∈ Finset.range (n₀ + 1), (1 + u i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self n₀)) hn₀
    rw [hfin0, zero_mul]

/-- A product `∏' n, (1 + f n z)` of entire factors with summable bounds on every ball is entire. -/
theorem differentiable_tprod_one_add_of_ball_bound (f : ℕ → ℂ → ℂ)
    (hf_diff : ∀ n : ℕ, Differentiable ℂ (f n))
    (hbound : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f n z‖ ≤ u n) :
    Differentiable ℂ (fun z : ℂ => ∏' n : ℕ, (1 + f n z)) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨u, hu, hbd⟩ := hbound R hR
  have hprod : HasProdLocallyUniformlyOn (fun n z => 1 + f n z)
      (fun z => ∏' n : ℕ, (1 + f n z)) (Metric.ball (0 : ℂ) R) :=
    hu.hasProdLocallyUniformlyOn_nat_one_add Metric.isOpen_ball (Eventually.of_forall hbd)
      (fun n => (hf_diff n).continuous.continuousOn)
  have hfin_diff : ∀ s : Finset ℕ, DifferentiableOn ℂ (fun z => ∏ n ∈ s, (1 + f n z)) (Metric.ball (0 : ℂ) R) := by
    intro s
    have hd : Differentiable ℂ (fun z => ∏ n ∈ s, (1 + f n z)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hstep : (fun z => ∏ n ∈ insert a s, (1 + f n z)) =
            fun z => (1 + f a z) * ∏ n ∈ s, (1 + f n z) := by
          funext z
          exact Finset.prod_insert ha
        rw [hstep]
        exact ((differentiable_const (1 : ℂ)).fun_add (hf_diff a)).fun_mul ih
    exact hd.differentiableOn
  have hd_ball : DifferentiableOn ℂ (fun z => ∏' n : ℕ, (1 + f n z)) (Metric.ball (0 : ℂ) R) :=
    hprod.differentiableOn (Eventually.of_forall hfin_diff) Metric.isOpen_ball
  have hz_mem : z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  exact hd_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hz_mem)

/-- The one-sided product `∏' n, (1 + q ^ (2 * n + 1) * x)`. -/
def oddProd (q x : ℂ) : ℂ := ∏' n : ℕ, (1 + q ^ (2 * n + 1) * x)

/-- The factors of `oddProd q x` are absolutely summable for `‖q‖ < 1`. -/
lemma summable_norm_oddTerm {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    Summable fun n : ℕ => ‖q ^ (2 * n + 1) * x‖ := by
  have hq2 : ‖q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h : (fun n : ℕ => ‖q ^ (2 * n + 1) * x‖) = fun n : ℕ => (‖q‖ * ‖x‖) * (‖q‖ ^ 2) ^ n := by
    funext n
    rw [norm_mul, norm_pow, pow_succ, pow_mul]
    ring
  rw [h]
  exact (summable_geometric_of_lt_one (by positivity) hq2).mul_left _

/-- The first factor of `oddProd` splits off, and the remaining product is `oddProd` at `q ^ 2 * x`. -/
lemma oddProd_eq_mul {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    oddProd q x = (1 + q * x) * oddProd q (q ^ 2 * x) := by
  have h := tprod_one_add_eq_zero_mul (u := fun n : ℕ => q ^ (2 * n + 1) * x)
    (summable_norm_oddTerm hq x)
  unfold oddProd
  rw [h]
  have h0 : (1 + q ^ (2 * 0 + 1) * x) = 1 + q * x := by norm_num
  rw [h0]
  congr 1
  refine tprod_congr fun n => ?_
  ring

/-- `oddProd q x` vanishes exactly when one of its factors does. -/
lemma oddProd_eq_zero_iff {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    oddProd q x = 0 ↔ ∃ n : ℕ, 1 + q ^ (2 * n + 1) * x = 0 :=
  tprod_one_add_eq_zero_iff (u := fun n : ℕ => q ^ (2 * n + 1) * x) (summable_norm_oddTerm hq x)

/-- `oddProd q` is entire for `‖q‖ < 1`. -/
lemma differentiable_oddProd {q : ℂ} (hq : ‖q‖ < 1) : Differentiable ℂ (oddProd q) := by
  have h := differentiable_tprod_one_add_of_ball_bound (fun (n : ℕ) (x : ℂ) => q ^ (2 * n + 1) * x)
    (fun n => by fun_prop) (fun R hR =>
      ⟨fun n => ‖q ^ (2 * n + 1) * (R : ℂ)‖, summable_norm_oddTerm hq (R : ℂ), fun n z hz => by
        show ‖q ^ (2 * n + 1) * z‖ ≤ ‖q ^ (2 * n + 1) * (R : ℂ)‖
        rw [norm_mul, norm_mul]
        have hz' : ‖z‖ ≤ ‖(R : ℂ)‖ := by
          rw [Metric.mem_ball, dist_zero_right] at hz
          rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
          exact hz.le
        exact mul_le_mul_of_nonneg_left hz' (norm_nonneg _)⟩)
  exact h

/-- `oddProd q (-q)` is nonzero: its factors are `1 - q ^ (2 * n + 2)`. -/
lemma oddProd_neg_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : oddProd q (-q) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (oddProd_eq_zero_iff hq _).mp h
  have h1 : q ^ (2 * n + 2) = 1 := by linear_combination -hn
  have h2 : ‖q‖ ^ (2 * n + 2) = 1 := by rw [← norm_pow, h1, norm_one]
  have h3 : ‖q‖ ^ (2 * n + 2) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

/-- Jacobi's nome `exp (π * I * τ)`, the square root of the modular parameter `exp (2 * π * I * τ)`. -/
def jacobiNome (τ : ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * τ)

/-- The function `exp (2 * π * I * w)`. -/
def expTwoPi (w : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * w)

/-- Jacobi's nome has norm below `1` in the upper half-plane. -/
lemma norm_jacobiNome_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖jacobiNome τ‖ < 1 := by
  unfold jacobiNome
  rw [Complex.norm_exp]
  have hre : (Real.pi * Complex.I * τ).re = -(Real.pi * τ.im) := by
    simp [Complex.mul_re]
  rw [hre]
  have hpi := Real.pi_pos
  have hneg : -(Real.pi * τ.im) < 0 := by nlinarith
  have h := Real.exp_lt_exp.mpr hneg
  rwa [Real.exp_zero] at h

/-- The two-sided product with the multipliers and the zeros of `jacobiTheta₂ · τ`. -/
def thetaProd (τ w : ℂ) : ℂ :=
  oddProd (jacobiNome τ) (expTwoPi w) * oddProd (jacobiNome τ) (expTwoPi (-w))

/-- `expTwoPi` is entire. -/
lemma differentiable_expTwoPi : Differentiable ℂ expTwoPi := by
  unfold expTwoPi
  fun_prop

/-- `thetaProd τ` is entire for `τ` in the upper half-plane. -/
lemma differentiable_thetaProd {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (thetaProd τ) := by
  have h := differentiable_oddProd (norm_jacobiNome_lt_one hτ)
  have h1 : Differentiable ℂ (fun w : ℂ => oddProd (jacobiNome τ) (expTwoPi w)) :=
    h.comp differentiable_expTwoPi
  have h2 : Differentiable ℂ (fun w : ℂ => oddProd (jacobiNome τ) (expTwoPi (-w))) :=
    h.comp (differentiable_expTwoPi.comp differentiable_id.neg)
  exact h1.mul h2

/-- `thetaProd τ` has period `1`. -/
lemma thetaProd_add_one (τ w : ℂ) : thetaProd τ (w + 1) = thetaProd τ w := by
  have h1 : expTwoPi (w + 1) = expTwoPi w := by
    unfold expTwoPi
    rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : expTwoPi (-(w + 1)) = expTwoPi (-w) := by
    unfold expTwoPi
    rw [show 2 * (Real.pi : ℂ) * Complex.I * -(w + 1) =
        2 * Real.pi * Complex.I * -w + -(2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  unfold thetaProd
  rw [h1, h2]

/-- The multiplier of `thetaProd τ` under `w ↦ w + τ` is the one of `jacobiTheta₂ · τ`. -/
lemma thetaProd_add_tau {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    thetaProd τ (w + τ) = Complex.exp (-Real.pi * Complex.I * (τ + 2 * w)) * thetaProd τ w := by
  have hq := norm_jacobiNome_lt_one hτ
  have hq2 : jacobiNome τ ^ 2 = Complex.exp (2 * (Real.pi * Complex.I * τ)) := by
    unfold jacobiNome
    rw [← Complex.exp_nat_mul]
    norm_num
  have h1 : expTwoPi (w + τ) = jacobiNome τ ^ 2 * expTwoPi w := by
    rw [hq2]
    unfold expTwoPi
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 : jacobiNome τ ^ 2 * expTwoPi (-(w + τ)) = expTwoPi (-w) := by
    rw [hq2]
    unfold expTwoPi
    rw [← Complex.exp_add]
    congr 1
    ring
  have hM1 : jacobiNome τ * expTwoPi (-(w + τ)) = Complex.exp (-Real.pi * Complex.I * (τ + 2 * w)) := by
    unfold jacobiNome expTwoPi
    rw [← Complex.exp_add]
    congr 1
    ring
  have hM2 : Complex.exp (-Real.pi * Complex.I * (τ + 2 * w)) * (jacobiNome τ * expTwoPi w) = 1 := by
    unfold jacobiNome expTwoPi
    rw [← Complex.exp_add, ← Complex.exp_add]
    rw [show -Real.pi * Complex.I * (τ + 2 * w) + (Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * w) = 0
      by ring, Complex.exp_zero]
  have e1 := oddProd_eq_mul hq (expTwoPi w)
  have e2 := oddProd_eq_mul hq (expTwoPi (-(w + τ)))
  rw [← h1] at e1
  rw [h2] at e2
  unfold thetaProd
  rw [e2, e1]
  linear_combination (oddProd (jacobiNome τ) (expTwoPi (w + τ)) * oddProd (jacobiNome τ) (expTwoPi (-w))) * hM1 -
    (oddProd (jacobiNome τ) (expTwoPi (w + τ)) * oddProd (jacobiNome τ) (expTwoPi (-w))) * hM2

/-- Every zero of `thetaProd τ` is a point of `(1 + τ) / 2 + ℤ + ℤ τ`. -/
lemma thetaProd_eq_zero_imp {τ : ℂ} (hτ : 0 < τ.im) {w : ℂ} (h0 : thetaProd τ w = 0) :
    ∃ m n : ℤ, w = (1 + τ) / 2 + m + n * τ := by
  have hq := norm_jacobiNome_lt_one hτ
  have key : ∀ v : ℂ, oddProd (jacobiNome τ) (expTwoPi v) = 0 →
      ∃ (m : ℤ) (n : ℕ), v = (1 + τ) / 2 + m - ((n : ℂ) + 1) * τ := by
    intro v hv
    obtain ⟨n, hn⟩ := (oddProd_eq_zero_iff hq _).mp hv
    have hexp : Complex.exp (((2 * n + 1 : ℕ) : ℂ) * (Real.pi * Complex.I * τ) +
        2 * Real.pi * Complex.I * v) = Complex.exp (Real.pi * Complex.I) := by
      rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      unfold jacobiNome expTwoPi at hn
      linear_combination hn
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨m, n, ?_⟩
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    push_cast at hm
    linear_combination hm
  rcases mul_eq_zero.mp h0 with h | h
  · obtain ⟨m, n, hv⟩ := key w h
    exact ⟨m, -((n : ℤ) + 1), by rw [hv]; push_cast; ring⟩
  · obtain ⟨m, n, hv⟩ := key (-w) h
    refine ⟨-1 - m, n, ?_⟩
    have hw : w = -(-w) := by ring
    rw [hw, hv]
    push_cast
    ring

/-- `thetaProd τ` has a simple zero at `(1 + τ) / 2`. -/
lemma thetaProd_base {τ : ℂ} (hτ : 0 < τ.im) :
    thetaProd τ ((1 + τ) / 2) = 0 ∧ deriv (thetaProd τ) ((1 + τ) / 2) ≠ 0 := by
  have hq := norm_jacobiNome_lt_one hτ
  have hA : jacobiNome τ * expTwoPi (-((1 + τ) / 2)) = -1 := by
    unfold jacobiNome expTwoPi
    rw [← Complex.exp_add, show Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * -((1 + τ) / 2) =
      -(Real.pi * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hB : expTwoPi ((1 + τ) / 2) = -jacobiNome τ := by
    unfold jacobiNome expTwoPi
    rw [show 2 * Real.pi * Complex.I * ((1 + τ) / 2) = Real.pi * Complex.I * τ + Real.pi * Complex.I
      by ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hC : jacobiNome τ ^ 2 * expTwoPi (-((1 + τ) / 2)) = -jacobiNome τ := by linear_combination jacobiNome τ * hA
  let G : ℂ → ℂ := fun w => oddProd (jacobiNome τ) (expTwoPi w) * oddProd (jacobiNome τ) (jacobiNome τ ^ 2 * expTwoPi (-w))
  have hfac : ∀ w, thetaProd τ w = (1 + jacobiNome τ * expTwoPi (-w)) * G w := by
    intro w
    unfold thetaProd
    rw [oddProd_eq_mul hq (expTwoPi (-w))]
    simp only [G]
    ring
  have hGd : Differentiable ℂ G := by
    have h := differentiable_oddProd hq
    have h1 : Differentiable ℂ (fun w : ℂ => oddProd (jacobiNome τ) (expTwoPi w)) :=
      h.comp differentiable_expTwoPi
    have h2 : Differentiable ℂ (fun w : ℂ => oddProd (jacobiNome τ) (jacobiNome τ ^ 2 * expTwoPi (-w))) :=
      h.comp ((differentiable_expTwoPi.comp differentiable_id.neg).const_mul _)
    exact h1.mul h2
  have hG0 : G ((1 + τ) / 2) ≠ 0 := by
    simp only [G]
    rw [hB, hC]
    exact mul_ne_zero (oddProd_neg_self_ne_zero hq) (oddProd_neg_self_ne_zero hq)
  have hd1 : HasDerivAt (fun w : ℂ => 1 + jacobiNome τ * expTwoPi (-w)) (2 * Real.pi * Complex.I)
      ((1 + τ) / 2) := by
    have h0 : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * -w) (2 * Real.pi * Complex.I * -1)
        ((1 + τ) / 2) := ((hasDerivAt_id' ((1 + τ) / 2)).neg).const_mul (2 * Real.pi * Complex.I)
    have h' : HasDerivAt (fun w : ℂ => 1 + jacobiNome τ * expTwoPi (-w))
        (jacobiNome τ * (Complex.exp (2 * Real.pi * Complex.I * -((1 + τ) / 2)) *
          (2 * Real.pi * Complex.I * -1))) ((1 + τ) / 2) := (h0.cexp.const_mul (jacobiNome τ)).const_add 1
    refine (h'.congr_deriv ?_)
    unfold expTwoPi at hA
    linear_combination (-(2 * Real.pi * Complex.I)) * hA
  have hT : HasDerivAt (thetaProd τ)
      (2 * Real.pi * Complex.I * G ((1 + τ) / 2) +
        (1 + jacobiNome τ * expTwoPi (-((1 + τ) / 2))) * deriv G ((1 + τ) / 2)) ((1 + τ) / 2) := by
    have hmul := hd1.mul (hGd ((1 + τ) / 2)).hasDerivAt
    exact hmul.congr_of_eventuallyEq (Eventually.of_forall hfac)
  constructor
  · rw [hfac, hA]
    ring
  · rw [hT.deriv, hA]
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    simpa using mul_ne_zero h2pi hG0

/-- The product side in the coordinate of the lattice. -/
def latticeThetaProd (L : PeriodPair) (z : ℂ) : ℂ :=
  thetaProd (ellipticTau L) ((1 + ellipticTau L) / 2 + z / L.ω₁)

/-- `latticeThetaProd L` is entire. -/
lemma differentiable_latticeThetaProd (L : PeriodPair) : Differentiable ℂ (latticeThetaProd L) := by
  have h := differentiable_thetaProd (ellipticTau_im_pos L)
  have haff : Differentiable ℂ (fun z : ℂ => (1 + ellipticTau L) / 2 + z / L.ω₁) := by fun_prop
  exact h.comp haff

/-- `ellipticTau L * L.ω₁` is `L.ω₂` or `-L.ω₂`, according to the orientation of the period pair. -/
lemma ellipticTau_mul_omega1 (L : PeriodPair) :
    ellipticTau L * L.ω₁ = L.ω₂ ∨ ellipticTau L * L.ω₁ = -L.ω₂ := by
  have hω := omega1_ne_zero L
  unfold ellipticTau
  split_ifs
  · left
    field_simp
  · right
    field_simp

/-- `latticeThetaProd L` has no zero off the lattice. -/
lemma latticeThetaProd_ne_zero (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    latticeThetaProd L z ≠ 0 := by
  intro h0
  obtain ⟨m, n, h⟩ := thetaProd_eq_zero_imp (ellipticTau_im_pos L) h0
  have hω := omega1_ne_zero L
  have h1 : z / L.ω₁ = m + n * ellipticTau L := by linear_combination h
  have hz' : z = (m : ℂ) * L.ω₁ + (n : ℂ) * (ellipticTau L * L.ω₁) := by
    field_simp at h1
    linear_combination h1
  apply hz
  rcases ellipticTau_mul_omega1 L with ht | ht
  · rw [hz', ht]
    exact int_comb_mem_lattice L m n
  · rw [hz', ht]
    have h2 := int_comb_mem_lattice L m (-n)
    have h3 : (m : ℂ) * L.ω₁ + ((-n : ℤ) : ℂ) * L.ω₂ = (m : ℂ) * L.ω₁ + (n : ℂ) * -L.ω₂ := by
      push_cast
      ring
    rwa [h3] at h2

/-- `latticeThetaProd L` has a simple zero at `0`. -/
lemma latticeThetaProd_zero (L : PeriodPair) :
    latticeThetaProd L 0 = 0 ∧ deriv (latticeThetaProd L) 0 ≠ 0 := by
  obtain ⟨h0, hd⟩ := thetaProd_base (ellipticTau_im_pos L)
  have hω := omega1_ne_zero L
  constructor
  · unfold latticeThetaProd
    rw [zero_div, add_zero]
    exact h0
  · have hT := (differentiable_thetaProd (ellipticTau_im_pos L)) ((1 + ellipticTau L) / 2)
    have haff : HasDerivAt (fun z : ℂ => (1 + ellipticTau L) / 2 + z / L.ω₁) (1 / L.ω₁) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).div_const L.ω₁).const_add ((1 + ellipticTau L) / 2)
    have hT' : HasDerivAt (thetaProd (ellipticTau L))
        (deriv (thetaProd (ellipticTau L)) ((1 + ellipticTau L) / 2))
        ((1 + ellipticTau L) / 2 + (0 : ℂ) / L.ω₁) := by
      rw [zero_div, add_zero]
      exact hT.hasDerivAt
    have hcomp := hT'.comp (0 : ℂ) haff
    have hderiv : deriv (latticeThetaProd L) 0 =
        deriv (thetaProd (ellipticTau L)) ((1 + ellipticTau L) / 2) * (1 / L.ω₁) := hcomp.deriv
    rw [hderiv]
    exact mul_ne_zero hd (one_div_ne_zero hω)

/-- The quotient of `ellipticTheta L` by the product side. -/
def thetaRatio (L : PeriodPair) (z : ℂ) : ℂ := ellipticTheta L z / latticeThetaProd L z

/-- The quotient has period `L.ω₁`. -/
lemma thetaRatio_add_omega1 (L : PeriodPair) (z : ℂ) :
    thetaRatio L (z + L.ω₁) = thetaRatio L z := by
  have hω := omega1_ne_zero L
  unfold thetaRatio latticeThetaProd
  rw [ellipticTheta_add_omega1]
  have harg : (1 + ellipticTau L) / 2 + (z + L.ω₁) / L.ω₁ =
      (1 + ellipticTau L) / 2 + z / L.ω₁ + 1 := by
    field_simp
    ring
  rw [harg, thetaProd_add_one]

/-- In the coordinate `w` the quotient is invariant under `w ↦ w + τ`. -/
lemma jacobiTheta2_div_thetaProd_add_tau {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    jacobiTheta₂ (w + τ) τ / thetaProd τ (w + τ) = jacobiTheta₂ w τ / thetaProd τ w := by
  rw [jacobiTheta₂_add_left', thetaProd_add_tau hτ]
  exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)

/-- The quotient has period `L.ω₂`. -/
lemma thetaRatio_add_omega2 (L : PeriodPair) (z : ℂ) :
    thetaRatio L (z + L.ω₂) = thetaRatio L z := by
  have hω := omega1_ne_zero L
  have hτ := ellipticTau_im_pos L
  unfold thetaRatio latticeThetaProd ellipticTheta
  rcases ellipticTau_mul_omega1 L with ht | ht
  · have harg : (1 + ellipticTau L) / 2 + (z + L.ω₂) / L.ω₁ =
        (1 + ellipticTau L) / 2 + z / L.ω₁ + ellipticTau L := by
      rw [← ht]
      field_simp
      ring
    rw [harg]
    exact jacobiTheta2_div_thetaProd_add_tau hτ _
  · have h2 : L.ω₂ = -(ellipticTau L * L.ω₁) := by
      rw [ht]
      ring
    have harg : (1 + ellipticTau L) / 2 + z / L.ω₁ =
        ((1 + ellipticTau L) / 2 + (z + L.ω₂) / L.ω₁) + ellipticTau L := by
      rw [h2]
      field_simp
      ring
    rw [harg]
    exact (jacobiTheta2_div_thetaProd_add_tau hτ _).symm

/-- The quotient is periodic for the lattice. -/
lemma thetaRatio_add_lattice (L : PeriodPair) {l : ℂ} (hl : l ∈ L.lattice) :
    ∀ z : ℂ, thetaRatio L (z + l) = thetaRatio L z := by
  have hneg : ∀ x : ℂ, (∀ z, thetaRatio L (z + x) = thetaRatio L z) →
      ∀ z, thetaRatio L (z + -x) = thetaRatio L z := by
    intro x hx z
    have h := hx (z + -x)
    rw [neg_add_cancel_right] at h
    exact h.symm
  refine Submodule.span_induction
    (p := fun x _ => ∀ z : ℂ, thetaRatio L (z + x) = thetaRatio L z) ?_ ?_ ?_ ?_ hl
  · rintro x (rfl | rfl)
    · exact thetaRatio_add_omega1 L
    · exact thetaRatio_add_omega2 L
  · intro z
    rw [add_zero]
  · intro x y _ _ hx hy z
    rw [← add_assoc, hy, hx]
  · intro a x _ hx
    induction a using Int.induction_on with
    | zero =>
      intro z
      rw [zero_smul, add_zero]
    | succ i ih =>
      intro z
      rw [add_smul, one_smul, ← add_assoc, hx, ih]
    | pred i ih =>
      intro z
      rw [sub_smul, one_smul, sub_eq_add_neg, ← add_assoc, hneg x hx, ih]

/-- The quotient, with the value at the lattice points that makes it continuous. -/
def thetaRatioExt (L : PeriodPair) (z : ℂ) : ℂ :=
  letI := Classical.propDecidable
  if z ∈ L.lattice then deriv (ellipticTheta L) 0 / deriv (latticeThetaProd L) 0 else thetaRatio L z

/-- The extended quotient is periodic for the lattice. -/
lemma thetaRatioExt_add_lattice (L : PeriodPair) {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    thetaRatioExt L (z + l) = thetaRatioExt L z := by
  classical
  by_cases hz : z ∈ L.lattice
  · have hzl : z + l ∈ L.lattice := L.lattice.add_mem hz hl
    simp [thetaRatioExt, hz, hzl]
  · have hzl : z + l ∉ L.lattice := fun hmem => hz (by simpa using L.lattice.sub_mem hmem hl)
    simp [thetaRatioExt, hz, hzl, thetaRatio_add_lattice L hl z]

/-- The extended quotient is differentiable at `0`. -/
lemma differentiableAt_thetaRatioExt_zero (L : PeriodPair) :
    DifferentiableAt ℂ (thetaRatioExt L) 0 := by
  classical
  have hT0 := latticeThetaProd_zero L
  let g : ℂ → ℂ := fun z => dslope (ellipticTheta L) 0 z / dslope (latticeThetaProd L) 0 z
  have hmem : (↑L.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have heq : thetaRatioExt L =ᶠ[𝓝 0] g := by
    filter_upwards [hmem] with z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp [thetaRatioExt, g, dslope_same, zero_mem]
    · have hzn : z ∉ L.lattice := fun hm => hz ⟨hm, hz0⟩
      have h1 : z * dslope (ellipticTheta L) 0 z = ellipticTheta L z := by
        simpa [smul_eq_mul] using sub_smul_dslope_of_zero (ellipticTheta_zero L) z
      have h2 : z * dslope (latticeThetaProd L) 0 z = latticeThetaProd L z := by
        simpa [smul_eq_mul] using sub_smul_dslope_of_zero hT0.1 z
      simp only [thetaRatioExt, hzn, ↓reduceIte, thetaRatio, g]
      rw [← h1, ← h2]
      exact mul_div_mul_left _ _ hz0
  have hAΘ : AnalyticAt ℂ (ellipticTheta L) 0 := analyticAt_ellipticTheta L 0
  have hAT : AnalyticAt ℂ (latticeThetaProd L) 0 :=
    ((differentiable_latticeThetaProd L).differentiableOn.analyticOnNhd isOpen_univ) 0 (Set.mem_univ 0)
  have hg : DifferentiableAt ℂ g 0 := by
    refine ((hAΘ.dslope 0).differentiableAt).div ((hAT.dslope 0).differentiableAt) ?_
    rw [dslope_same]
    exact hT0.2
  exact hg.congr_of_eventuallyEq heq

/-- The extended quotient is entire. -/
lemma differentiable_thetaRatioExt (L : PeriodPair) : Differentiable ℂ (thetaRatioExt L) := by
  classical
  intro z
  by_cases hz : z ∈ L.lattice
  · have hfun : thetaRatioExt L = fun w => thetaRatioExt L (w - z) := by
      funext w
      have h := thetaRatioExt_add_lattice L hz (w - z)
      rw [sub_add_cancel] at h
      exact h
    rw [hfun]
    have h0 : DifferentiableAt ℂ (thetaRatioExt L) (z - z) := by
      rw [sub_self]
      exact differentiableAt_thetaRatioExt_zero L
    have hsub : DifferentiableAt ℂ (fun w : ℂ => w - z) z := differentiableAt_id.sub_const z
    exact DifferentiableAt.comp (f := fun w : ℂ => w - z) z h0 hsub
  · have hmem : (↑L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
    have heq : thetaRatioExt L =ᶠ[𝓝 z] thetaRatio L := by
      filter_upwards [hmem] with w hw
      have hw' : w ∉ L.lattice := hw
      simp [thetaRatioExt, hw']
    have hd : DifferentiableAt ℂ (thetaRatio L) z :=
      ((differentiable_ellipticTheta L) z).div ((differentiable_latticeThetaProd L) z)
        (latticeThetaProd_ne_zero L hz)
    exact hd.congr_of_eventuallyEq heq

/-- The zeros of `ellipticTheta L` are exactly the points of `L.lattice`, and they are simple. -/
theorem ellipticTheta_simple_lattice_zeros :
    ∀ L : PeriodPair, (∀ z : ℂ, ellipticTheta L z = 0 ↔ z ∈ L.lattice) ∧ (∀ l ∈ L.lattice, deriv (ellipticTheta L) l ≠ 0) := by
  intro L
  classical
  have hd := differentiable_thetaRatioExt L
  have hcompact : IsCompact (Set.range (thetaRatioExt L)) :=
    IsZLattice.isCompact_range_of_periodic L.lattice (thetaRatioExt L) hd.continuous
      (fun z w hw => thetaRatioExt_add_lattice L hw z)
  have hconst : ∀ z, thetaRatioExt L z = thetaRatioExt L 0 := fun z =>
    hd.apply_eq_apply_of_bounded hcompact.isBounded z 0
  have h0 : thetaRatioExt L 0 = deriv (ellipticTheta L) 0 / deriv (latticeThetaProd L) 0 := by
    simp [thetaRatioExt, zero_mem]
  have hoff : ∀ z, z ∉ L.lattice → ellipticTheta L z =
      deriv (ellipticTheta L) 0 / deriv (latticeThetaProd L) 0 * latticeThetaProd L z := by
    intro z hz
    have h1 := hconst z
    rw [h0] at h1
    have h2 : thetaRatioExt L z = ellipticTheta L z / latticeThetaProd L z := by
      simp [thetaRatioExt, hz, thetaRatio]
    rw [h2] at h1
    exact (div_eq_iff (latticeThetaProd_ne_zero L hz)).mp h1
  obtain ⟨z₁, hz₁⟩ := exists_ellipticTheta_ne_zero L
  have hz₁L : z₁ ∉ L.lattice := fun hm => hz₁ (ellipticTheta_lattice_zero L z₁ hm)
  have hc0 : deriv (ellipticTheta L) 0 / deriv (latticeThetaProd L) 0 ≠ 0 := by
    intro hc0
    apply hz₁
    rw [hoff z₁ hz₁L, hc0, zero_mul]
  have hderiv0 : deriv (ellipticTheta L) 0 ≠ 0 := by
    intro h
    apply hc0
    rw [h, zero_div]
  refine ⟨fun z => ⟨fun hz => ?_, fun hz => ellipticTheta_lattice_zero L z hz⟩, ?_⟩
  · by_contra hzn
    have h := hoff z hzn
    rw [hz] at h
    exact mul_ne_zero hc0 (latticeThetaProd_ne_zero L hzn) h.symm
  · intro l hl
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
    have hfun : (fun w : ℂ => ellipticTheta L (w + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂))) =
        (fun w : ℂ => ellipticThetaMultiplier L n w * ellipticTheta L w) := by
      ext w
      exact ellipticTheta_add_int_comb L w m n
    have hderiv_lhs : deriv (fun w : ℂ => ellipticTheta L (w + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂))) 0 =
        deriv (ellipticTheta L) (0 + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) :=
      deriv_comp_add_const (ellipticTheta L) _ 0
    have hderiv_rhs : deriv (fun w : ℂ => ellipticThetaMultiplier L n w * ellipticTheta L w) 0 =
        ellipticThetaMultiplier L n 0 * deriv (ellipticTheta L) 0 := by
      have hmul := deriv_mul ((differentiable_ellipticThetaMultiplier L n) 0)
        ((differentiable_ellipticTheta L) 0)
      rw [ellipticTheta_zero L, mul_zero, zero_add] at hmul
      exact hmul
    rw [hfun, zero_add] at hderiv_lhs
    rw [← hderiv_lhs, hderiv_rhs]
    refine mul_ne_zero ?_ hderiv0
    unfold ellipticThetaMultiplier
    exact Complex.exp_ne_zero _

/-- Canonical constant normalizing the logarithmic derivative of `ellipticTheta` to `-℘_L`. -/
noncomputable def zetaConst (L : PeriodPair) : ℂ :=
  PeriodPair.weierstrassP L (L.ω₁ / 2) +
    deriv (fun w : ℂ => deriv (ellipticTheta L) w / ellipticTheta L w) (L.ω₁ / 2)

/-- Closed-form Weierstrass zeta function constructed from `ellipticTheta` without contour integrals. -/
noncomputable def weierstrassZeta (L : PeriodPair) (z : ℂ) : ℂ :=
  letI := Classical.propDecidable
  if z ∈ L.lattice then 0
  else deriv (ellipticTheta L) z / ellipticTheta L z +
    Real.pi * Complex.I / L.ω₁ - zetaConst L * z

/-- First Weierstrass quasi-period `η₁(L) = 2 * ζ_L(ω₁ / 2)`. -/
noncomputable def weierstrassEta1 (L : PeriodPair) : ℂ :=
  2 * weierstrassZeta L (L.ω₁ / 2)

/-- Second Weierstrass quasi-period `η₂(L) = 2 * ζ_L(ω₂ / 2)`. -/
noncomputable def weierstrassEta2 (L : PeriodPair) : ℂ :=
  2 * weierstrassZeta L (L.ω₂ / 2)

/-- Entire order-two pole-clearing numerator matching `(ellipticTheta L z)^2 * weierstrassZeta L z`. -/
noncomputable def ellipticZetaPsi (L : PeriodPair) (z : ℂ) : ℂ :=
  ellipticTheta L z * deriv (ellipticTheta L) z +
    (Real.pi * Complex.I / L.ω₁ - zetaConst L * z) * ellipticTheta L z ^ 2

/-- Reflection identity relating `ellipticTheta L (-z)` and `ellipticTheta L z`. -/
theorem ellipticTheta_neg (L : PeriodPair) (z : ℂ) :
    ellipticTheta L (-z) =
      -Complex.exp (2 * Real.pi * Complex.I * z / L.ω₁) * ellipticTheta L z := by
  unfold ellipticTheta
  set τ := ellipticTau L
  set w := (1 + τ) / 2 + z / L.ω₁
  have harg : (1 + τ) / 2 + (-z) / L.ω₁ = (-w + ((1 : ℤ) : ℂ) * τ) + ((1 : ℤ) : ℂ) := by
    dsimp [w]
    push_cast
    ring
  rw [harg, jacobiTheta2_add_int, jacobiTheta2_add_int_mul_tau, jacobiTheta₂_neg_left]
  have hexp : Complex.exp (-Real.pi * Complex.I * (((1 : ℤ) : ℂ) ^ 2 * τ + 2 * ((1 : ℤ) : ℂ) * (-w))) =
      -Complex.exp (2 * Real.pi * Complex.I * z / L.ω₁) := by
    have hω₁ := omega1_ne_zero L
    have heq : -Real.pi * Complex.I * (((1 : ℤ) : ℂ) ^ 2 * τ + 2 * ((1 : ℤ) : ℂ) * (-w)) =
        (2 * Real.pi * Complex.I * z / L.ω₁) + Real.pi * Complex.I := by
      dsimp [w]
      push_cast
      field_simp
      ring
    rw [heq, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hexp]

/-- `ellipticZetaPsi L` is entire on `ℂ`. -/
theorem differentiable_ellipticZetaPsi (L : PeriodPair) :
    Differentiable ℂ (ellipticZetaPsi L) := by
  have hθ : Differentiable ℂ (ellipticTheta L) := differentiable_ellipticTheta L
  have hθ' : Differentiable ℂ (deriv (ellipticTheta L)) := by
    intro z
    exact ((analyticAt_ellipticTheta L z).deriv).differentiableAt
  unfold ellipticZetaPsi
  exact (hθ.fun_mul hθ').fun_add
    (((differentiable_const _).fun_sub ((differentiable_const _).fun_mul differentiable_id)).fun_mul (hθ.fun_pow 2))

private def thetaLogDeriv (L : PeriodPair) (z : ℂ) : ℂ :=
  deriv (ellipticTheta L) z / ellipticTheta L z

private lemma ellipticTheta_ne_zero_of_notMem_lattice (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    ellipticTheta L z ≠ 0 :=
  fun h0 => hz (((ellipticTheta_simple_lattice_zeros L).1 z).mp h0)

private lemma deriv_ellipticTheta_zero_ne_zero (L : PeriodPair) :
    deriv (ellipticTheta L) 0 ≠ 0 :=
  (ellipticTheta_simple_lattice_zeros L).2 0 (zero_mem L.lattice)

private lemma analyticAt_thetaLogDeriv (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ (thetaLogDeriv L) z :=
  ((analyticAt_ellipticTheta L z).deriv).div (analyticAt_ellipticTheta L z)
    (ellipticTheta_ne_zero_of_notMem_lattice L hz)

private def thetaLogShift (L : PeriodPair) (n : ℤ) : ℂ :=
  let k : ℤ := if 0 < (L.ω₂ / L.ω₁).im then n else -n;
  -(2 * Real.pi * Complex.I * (k : ℂ) / L.ω₁)

private lemma hasDerivAt_ellipticThetaMultiplier (L : PeriodPair) (n : ℤ) (z : ℂ) :
    HasDerivAt (ellipticThetaMultiplier L n) (thetaLogShift L n * ellipticThetaMultiplier L n z) z := by
  unfold ellipticThetaMultiplier thetaLogShift
  dsimp only
  set k : ℤ := if 0 < (L.ω₂ / L.ω₁).im then n else -n
  have h1 : HasDerivAt (fun w : ℂ => (1 + ellipticTau L) / 2 + w / L.ω₁) (1 / L.ω₁) z := by
    have hdiv : HasDerivAt (fun w : ℂ => w / L.ω₁) (1 / L.ω₁) z :=
      (hasDerivAt_id' z).div_const L.ω₁
    exact hdiv.const_add ((1 + ellipticTau L) / 2)
  have h2 : HasDerivAt
      (fun w : ℂ => -Real.pi * Complex.I * ((k : ℂ) ^ 2 * ellipticTau L +
        2 * (k : ℂ) * ((1 + ellipticTau L) / 2 + w / L.ω₁)))
      (-Real.pi * Complex.I * (2 * (k : ℂ) * (1 / L.ω₁))) z :=
    (((h1.const_mul (2 * (k : ℂ))).const_add ((k : ℂ) ^ 2 * ellipticTau L)).const_mul
      (-Real.pi * Complex.I))
  refine h2.cexp.congr_deriv ?_
  ring

private lemma thetaLogDeriv_add_int_comb (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) (m n : ℤ) :
    thetaLogDeriv L (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) =
      thetaLogDeriv L z + thetaLogShift L n := by
  let l : ℂ := (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂
  have hfun : (fun w : ℂ => ellipticTheta L (w + l)) =
      (fun w : ℂ => ellipticThetaMultiplier L n w * ellipticTheta L w) := by
    ext w
    exact ellipticTheta_add_int_comb L w m n
  have hmul : HasDerivAt (fun w : ℂ => ellipticThetaMultiplier L n w * ellipticTheta L w)
      ((thetaLogShift L n * ellipticThetaMultiplier L n z) * ellipticTheta L z +
        ellipticThetaMultiplier L n z * deriv (ellipticTheta L) z) z :=
    (hasDerivAt_ellipticThetaMultiplier L n z).mul ((differentiable_ellipticTheta L z).hasDerivAt)
  have hderiv_eq : deriv (ellipticTheta L) (z + l) =
      (thetaLogShift L n * ellipticThetaMultiplier L n z) * ellipticTheta L z +
        ellipticThetaMultiplier L n z * deriv (ellipticTheta L) z := by
    rw [← deriv_comp_add_const (ellipticTheta L) l z, hfun, hmul.deriv]
  have hval : ellipticTheta L (z + l) = ellipticThetaMultiplier L n z * ellipticTheta L z :=
    ellipticTheta_add_int_comb L z m n
  have hm_ne : ellipticThetaMultiplier L n z ≠ 0 := by
    unfold ellipticThetaMultiplier
    exact Complex.exp_ne_zero _
  have ht_ne : ellipticTheta L z ≠ 0 := ellipticTheta_ne_zero_of_notMem_lattice L hz
  unfold thetaLogDeriv
  change deriv (ellipticTheta L) (z + l) / ellipticTheta L (z + l) =
    deriv (ellipticTheta L) z / ellipticTheta L z + thetaLogShift L n
  rw [hderiv_eq, hval]
  field_simp [hm_ne, ht_ne]
  ring

/-- `weierstrassZeta L` is an odd function on `ℂ`. -/
theorem weierstrassZeta_neg :
    ∀ (L : PeriodPair) (z : ℂ), weierstrassZeta L (-z) = -weierstrassZeta L z := by
  intro L z
  classical
  by_cases hz : z ∈ L.lattice
  · have hneg : -z ∈ L.lattice := L.lattice.neg_mem hz
    simp [weierstrassZeta, hz, hneg]
  · have hneg : -z ∉ L.lattice := fun hm => hz (by simpa using L.lattice.neg_mem hm)
    let e : ℂ → ℂ := fun w => -Complex.exp (2 * Real.pi * Complex.I * w / L.ω₁)
    have he : HasDerivAt e (e z * (2 * Real.pi * Complex.I / L.ω₁)) z := by
      have harg : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * w / L.ω₁)
          (2 * Real.pi * Complex.I * 1 / L.ω₁) z :=
        ((hasDerivAt_id' z).const_mul (2 * Real.pi * Complex.I)).div_const L.ω₁
      exact (harg.cexp.neg).congr_deriv (by dsimp [e]; ring)
    have hmul : HasDerivAt (fun w : ℂ => e w * ellipticTheta L w)
        ((e z * (2 * Real.pi * Complex.I / L.ω₁)) * ellipticTheta L z +
          e z * deriv (ellipticTheta L) z) z :=
      he.mul ((differentiable_ellipticTheta L z).hasDerivAt)
    have hcomp : HasDerivAt (fun w : ℂ => ellipticTheta L (-w)) (-deriv (ellipticTheta L) (-z)) z := by
      have h0 := (differentiable_ellipticTheta L (-z)).hasDerivAt.comp z (hasDerivAt_id' z).neg
      exact h0.congr_deriv (by ring)
    have hfun_eq : (fun w : ℂ => ellipticTheta L (-w)) = fun w : ℂ => e w * ellipticTheta L w := by
      ext w
      exact ellipticTheta_neg L w
    have hdeq : -deriv (ellipticTheta L) (-z) =
        (e z * (2 * Real.pi * Complex.I / L.ω₁)) * ellipticTheta L z +
          e z * deriv (ellipticTheta L) z :=
      hcomp.unique (hmul.congr_of_eventuallyEq (Eventually.of_forall (fun w => ellipticTheta_neg L w)))
    have he_ne : e z ≠ 0 := by
      dsimp [e]
      exact neg_ne_zero.mpr (Complex.exp_ne_zero _)
    have ht_ne : ellipticTheta L z ≠ 0 := ellipticTheta_ne_zero_of_notMem_lattice L hz
    have hderiv_neg : deriv (ellipticTheta L) (-z) =
        -((e z * (2 * Real.pi * Complex.I / L.ω₁)) * ellipticTheta L z +
          e z * deriv (ellipticTheta L) z) := by
      linear_combination -hdeq
    have hval_neg : ellipticTheta L (-z) = e z * ellipticTheta L z := ellipticTheta_neg L z
    have hlog : deriv (ellipticTheta L) (-z) / ellipticTheta L (-z) =
        -(deriv (ellipticTheta L) z / ellipticTheta L z) - 2 * Real.pi * Complex.I / L.ω₁ := by
      rw [hderiv_neg, hval_neg]
      field_simp [he_ne, ht_ne]
      ring
    simp only [weierstrassZeta, hz, hneg, ↓reduceIte, hlog]
    ring

private def hLog (L : PeriodPair) (z : ℂ) : ℂ :=
  deriv (dslope (ellipticTheta L) 0) z / dslope (ellipticTheta L) 0 z

private lemma analyticAt_hLog_zero (L : PeriodPair) : AnalyticAt ℂ (hLog L) 0 := by
  have hg : AnalyticAt ℂ (dslope (ellipticTheta L) 0) 0 := (analyticAt_ellipticTheta L 0).dslope 0
  exact hg.deriv.div hg (by rw [dslope_same]; exact deriv_ellipticTheta_zero_ne_zero L)

private lemma thetaLogDeriv_eq_inv_add_hLog (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    thetaLogDeriv L z = 1 / z + hLog L z := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem L.lattice)
  have hfac : ∀ w : ℂ, ellipticTheta L w = w * dslope (ellipticTheta L) 0 w := fun w => by
    simpa [smul_eq_mul] using (sub_smul_dslope_of_zero (ellipticTheta_zero L) w).symm
  have hg_diff : DifferentiableAt ℂ (dslope (ellipticTheta L) 0) z :=
    ((analyticAt_ellipticTheta L z).dslope 0).differentiableAt
  have hmul : HasDerivAt (fun w : ℂ => w * dslope (ellipticTheta L) 0 w)
      (1 * dslope (ellipticTheta L) 0 z + z * deriv (dslope (ellipticTheta L) 0) z) z :=
    (hasDerivAt_id' z).mul hg_diff.hasDerivAt
  have hderiv : deriv (ellipticTheta L) z =
      dslope (ellipticTheta L) 0 z + z * deriv (dslope (ellipticTheta L) 0) z := by
    simpa [one_mul] using (hmul.congr_of_eventuallyEq (Eventually.of_forall hfac)).deriv
  have hg_ne : dslope (ellipticTheta L) 0 z ≠ 0 := by
    intro h0
    apply ellipticTheta_ne_zero_of_notMem_lattice L hz
    rw [hfac z, h0, mul_zero]
  unfold thetaLogDeriv hLog
  rw [hderiv, hfac z]
  field_simp [hz0, hg_ne]

private lemma deriv_thetaLogDeriv_add_weierstrassP_eq (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (thetaLogDeriv L) z + PeriodPair.weierstrassP L z =
      deriv (hLog L) z + PeriodPair.weierstrassPExcept L 0 z := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem L.lattice)
  have hg_ne : dslope (ellipticTheta L) 0 z ≠ 0 := by
    have hfac : ellipticTheta L z = z * dslope (ellipticTheta L) 0 z := by
      simpa [smul_eq_mul] using (sub_smul_dslope_of_zero (ellipticTheta_zero L) z).symm
    intro h0
    apply ellipticTheta_ne_zero_of_notMem_lattice L hz
    rw [hfac, h0, mul_zero]
  have hmem : (↑L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have heq : thetaLogDeriv L =ᶠ[𝓝 z] fun w => 1 / w + hLog L w := by
    filter_upwards [hmem] with w hw
    exact thetaLogDeriv_eq_inv_add_hLog L hw
  have h1 : HasDerivAt (fun w : ℂ => 1 / w) (-1 / z ^ 2) z := by
    have hinv := (hasDerivAt_inv hz0).congr_of_eventuallyEq (Eventually.of_forall one_div)
    exact hinv.congr_deriv (by ring)
  have hhLog_diff : DifferentiableAt ℂ (hLog L) z := by
    have hg : AnalyticAt ℂ (dslope (ellipticTheta L) 0) z := (analyticAt_ellipticTheta L z).dslope 0
    exact (hg.deriv.div hg hg_ne).differentiableAt
  have hderiv_log : deriv (thetaLogDeriv L) z = -1 / z ^ 2 + deriv (hLog L) z :=
    ((h1.add hhLog_diff.hasDerivAt).congr_of_eventuallyEq heq).deriv
  have hwp : PeriodPair.weierstrassPExcept L 0 z + 1 / z ^ 2 = PeriodPair.weierstrassP L z := by
    have h0 := L.weierstrassPExcept_add ⟨0, zero_mem L.lattice⟩ z
    simpa using h0
  rw [hderiv_log, ← hwp]
  ring

private def zetaDerivGapExt (L : PeriodPair) (z : ℂ) : ℂ :=
  letI := Classical.propDecidable
  if z ∈ L.lattice then deriv (hLog L) 0 + PeriodPair.weierstrassPExcept L 0 0
  else deriv (thetaLogDeriv L) z + PeriodPair.weierstrassP L z

private lemma zetaDerivGapExt_add_lattice (L : PeriodPair) {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    zetaDerivGapExt L (z + l) = zetaDerivGapExt L z := by
  classical
  by_cases hz : z ∈ L.lattice
  · have hzl : z + l ∈ L.lattice := L.lattice.add_mem hz hl
    simp [zetaDerivGapExt, hz, hzl]
  · have hzl : z + l ∉ L.lattice := fun hmem => hz (by simpa using L.lattice.sub_mem hmem hl)
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
    have hmem : (↑L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
    have heq : (fun w : ℂ => thetaLogDeriv L (w + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂))) =ᶠ[𝓝 z]
        fun w : ℂ => thetaLogDeriv L w + thetaLogShift L n := by
      filter_upwards [hmem] with w hw
      exact thetaLogDeriv_add_int_comb L hw m n
    have hd1 : HasDerivAt (fun w : ℂ => thetaLogDeriv L w + thetaLogShift L n)
        (deriv (thetaLogDeriv L) z) z :=
      (analyticAt_thetaLogDeriv L hz).differentiableAt.hasDerivAt.add_const (thetaLogShift L n)
    have hderiv_eq : deriv (thetaLogDeriv L) (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) =
        deriv (thetaLogDeriv L) z := by
      have hd2 := (hd1.congr_of_eventuallyEq heq).deriv
      rw [deriv_comp_add_const (thetaLogDeriv L) ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) z] at hd2
      exact hd2
    have hwp : PeriodPair.weierstrassP L (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) =
        PeriodPair.weierstrassP L z :=
      L.weierstrassP_add_coe z ⟨(m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂, hl⟩
    simp only [zetaDerivGapExt, hz, hzl, ↓reduceIte, hderiv_eq, hwp]

private lemma differentiableAt_zetaDerivGapExt_zero (L : PeriodPair) :
    DifferentiableAt ℂ (zetaDerivGapExt L) 0 := by
  classical
  let g : ℂ → ℂ := fun z => deriv (hLog L) z + PeriodPair.weierstrassPExcept L 0 z
  have hmem : (↑L.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have heq : zetaDerivGapExt L =ᶠ[𝓝 0] g := by
    filter_upwards [hmem] with z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp [zetaDerivGapExt, g, zero_mem]
    · have hzn : z ∉ L.lattice := fun hm => hz ⟨hm, hz0⟩
      simp only [zetaDerivGapExt, hzn, ↓reduceIte, g]
      exact deriv_thetaLogDeriv_add_weierstrassP_eq L hzn
  have hg : DifferentiableAt ℂ g 0 :=
    (analyticAt_hLog_zero L).deriv.differentiableAt.add
      ((L.differentiableOn_weierstrassPExcept 0).differentiableAt hmem)
  exact hg.congr_of_eventuallyEq heq

private lemma differentiable_zetaDerivGapExt (L : PeriodPair) :
    Differentiable ℂ (zetaDerivGapExt L) := by
  classical
  intro z
  by_cases hz : z ∈ L.lattice
  · have hfun : zetaDerivGapExt L = fun w => zetaDerivGapExt L (w - z) := by
      funext w
      have h := zetaDerivGapExt_add_lattice L hz (w - z)
      rw [sub_add_cancel] at h
      exact h
    rw [hfun]
    have h0 : DifferentiableAt ℂ (zetaDerivGapExt L) (z - z) := by
      rw [sub_self]
      exact differentiableAt_zetaDerivGapExt_zero L
    exact DifferentiableAt.comp (f := fun w : ℂ => w - z) z h0 (differentiableAt_id.sub_const z)
  · have hmem : (↑L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
    have heq : zetaDerivGapExt L =ᶠ[𝓝 z]
        fun w => deriv (thetaLogDeriv L) w + PeriodPair.weierstrassP L w := by
      filter_upwards [hmem] with w hw
      have hw' : w ∉ L.lattice := hw
      simp [zetaDerivGapExt, hw']
    have hd : DifferentiableAt ℂ (fun w => deriv (thetaLogDeriv L) w + PeriodPair.weierstrassP L w) z :=
      (analyticAt_thetaLogDeriv L hz).deriv.differentiableAt.add
        (L.differentiableOn_weierstrassP.differentiableAt hmem)
    exact hd.congr_of_eventuallyEq heq

private lemma deriv_thetaLogDeriv_add_weierstrassP_eq_zetaConst (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (thetaLogDeriv L) z + PeriodPair.weierstrassP L z = zetaConst L := by
  classical
  have hd := differentiable_zetaDerivGapExt L
  have hcompact : IsCompact (Set.range (zetaDerivGapExt L)) :=
    IsZLattice.isCompact_range_of_periodic L.lattice (zetaDerivGapExt L) hd.continuous
      (fun w l hl => zetaDerivGapExt_add_lattice L hl w)
  have hconst := hd.apply_eq_apply_of_bounded hcompact.isBounded z (L.ω₁ / 2)
  have hhalf : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  simp only [zetaDerivGapExt, hz, hhalf, ↓reduceIte] at hconst
  rw [hconst]
  unfold zetaConst thetaLogDeriv
  ring

/-- Away from `L.lattice`, `weierstrassZeta L` has derivative `-PeriodPair.weierstrassP L z`. -/
theorem hasDerivAt_weierstrassZeta :
    ∀ (L : PeriodPair) (z : ℂ), z ∉ L.lattice → HasDerivAt (weierstrassZeta L) (-PeriodPair.weierstrassP L z) z := by
  intro L z hz
  classical
  have hmem : (↑L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have heq : weierstrassZeta L =ᶠ[𝓝 z]
      fun w => thetaLogDeriv L w + Real.pi * Complex.I / L.ω₁ - zetaConst L * w := by
    filter_upwards [hmem] with w hw
    have hw' : w ∉ L.lattice := hw
    simp [weierstrassZeta, thetaLogDeriv, hw']
  have hd : HasDerivAt (fun w : ℂ => thetaLogDeriv L w + Real.pi * Complex.I / L.ω₁ - zetaConst L * w)
      (deriv (thetaLogDeriv L) z - zetaConst L) z := by
    have h1 := ((analyticAt_thetaLogDeriv L hz).differentiableAt.hasDerivAt).add_const (Real.pi * Complex.I / L.ω₁)
    have h2 : HasDerivAt (fun w : ℂ => zetaConst L * w) (zetaConst L) z := by
      simpa using (hasDerivAt_id' z).const_mul (zetaConst L)
    exact h1.sub h2
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  have hgap := deriv_thetaLogDeriv_add_weierstrassP_eq_zetaConst L hz
  linear_combination hgap

/-- `weierstrassZeta L z - 1 / z` approaches `0` as `z → 0` through nonzero points. -/
theorem weierstrassZeta_sub_inv_tendsto_zero :
    ∀ L : PeriodPair, Filter.Tendsto (fun z : ℂ => weierstrassZeta L z - 1 / z) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 0) := by
  intro L
  classical
  let R : ℂ → ℂ := fun z => hLog L z + Real.pi * Complex.I / L.ω₁ - zetaConst L * z
  have hR_cont : ContinuousAt R 0 := by
    have h1 : ContinuousAt (hLog L) 0 := (analyticAt_hLog_zero L).continuousAt
    exact (h1.fun_add continuousAt_const).fun_sub (continuousAt_const.fun_mul continuousAt_id)
  have hR_tend : Tendsto R (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (𝓝 (R 0)) :=
    hR_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hmem_lat : (↑L.lattice \ {(0 : ℂ)})ᶜ ∈ nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ :=
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  have hmem_ne : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ := self_mem_nhdsWithin
  have heq : (fun z : ℂ => weierstrassZeta L z - 1 / z) =ᶠ[nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ] R := by
    filter_upwards [hmem_lat, hmem_ne] with z hz hz0
    have hzn : z ∉ L.lattice := fun hm => hz ⟨hm, hz0⟩
    simp only [weierstrassZeta, hzn, ↓reduceIte]
    change thetaLogDeriv L z + Real.pi * Complex.I / L.ω₁ - zetaConst L * z - 1 / z = R z
    rw [thetaLogDeriv_eq_inv_add_hLog L hzn]
    dsimp [R]
    ring
  have hf_tend : Tendsto (fun z : ℂ => weierstrassZeta L z - 1 / z)
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (𝓝 (R 0)) :=
    hR_tend.congr' heq.symm
  have hneg_tend : Tendsto (fun z : ℂ => -z)
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem_ne] with z hz0
      simpa using neg_ne_zero.mpr hz0
  have h1 : Tendsto (fun z : ℂ => weierstrassZeta L (-z) - 1 / (-z))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (𝓝 (R 0)) :=
    hf_tend.comp hneg_tend
  have h2 : Tendsto (fun z : ℂ => weierstrassZeta L (-z) - 1 / (-z))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (𝓝 (-R 0)) := by
    refine hf_tend.neg.congr fun z => ?_
    rw [weierstrassZeta_neg]
    ring
  have hR0_eq : R 0 = -R 0 := tendsto_nhds_unique h1 h2
  have hR0 : R 0 = 0 := CharZero.eq_neg_self_iff.mp hR0_eq
  rwa [hR0] at hf_tend

private lemma weierstrassZeta_add_int_comb (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) (m n : ℤ) :
    weierstrassZeta L (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) =
      weierstrassZeta L z + (thetaLogShift L n - zetaConst L * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) := by
  classical
  have hzl : z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) ∉ L.lattice := fun hmem =>
    hz (by simpa using L.lattice.sub_mem hmem (int_comb_mem_lattice L m n))
  simp only [weierstrassZeta, hz, hzl, ↓reduceIte]
  change thetaLogDeriv L (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) +
      Real.pi * Complex.I / L.ω₁ - zetaConst L * (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) =
    thetaLogDeriv L z + Real.pi * Complex.I / L.ω₁ - zetaConst L * z +
      (thetaLogShift L n - zetaConst L * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂))
  rw [thetaLogDeriv_add_int_comb L hz m n]
  ring

private lemma weierstrassEta1_eq (L : PeriodPair) :
    weierstrassEta1 L = -zetaConst L * L.ω₁ := by
  have hhalf : -(L.ω₁ / 2) ∉ L.lattice := fun hm =>
    L.ω₁_div_two_notMem_lattice (by simpa using L.lattice.neg_mem hm)
  have hshift := weierstrassZeta_add_int_comb L hhalf 1 0
  have harg : -(L.ω₁ / 2) + ((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂ = L.ω₁ / 2 := by
    push_cast
    ring
  have harg' : -(L.ω₁ / 2) + (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) = L.ω₁ / 2 := by
    push_cast
    ring
  have hs0 : thetaLogShift L 0 = 0 := by
    simp [thetaLogShift]
  rw [harg', hs0, weierstrassZeta_neg] at hshift
  have h2z : 2 * weierstrassZeta L (L.ω₁ / 2) = -zetaConst L * L.ω₁ := by
    push_cast at hshift
    linear_combination hshift
  simpa [weierstrassEta1] using h2z

private lemma weierstrassEta2_eq (L : PeriodPair) :
    weierstrassEta2 L = thetaLogShift L 1 - zetaConst L * L.ω₂ := by
  have hhalf : -(L.ω₂ / 2) ∉ L.lattice := fun hm =>
    L.ω₂_div_two_notMem_lattice (by simpa using L.lattice.neg_mem hm)
  have hshift := weierstrassZeta_add_int_comb L hhalf 0 1
  have harg : -(L.ω₂ / 2) + (((0 : ℤ) : ℂ) * L.ω₁ + ((1 : ℤ) : ℂ) * L.ω₂) = L.ω₂ / 2 := by
    push_cast
    ring
  rw [harg, weierstrassZeta_neg] at hshift
  have h2z : 2 * weierstrassZeta L (L.ω₂ / 2) = thetaLogShift L 1 - zetaConst L * L.ω₂ := by
    push_cast at hshift
    linear_combination hshift
  simpa [weierstrassEta2] using h2z

/-- Quasi-periodicity of `weierstrassZeta L` under translation by `L.ω₁`. -/
theorem weierstrassZeta_add_omega1 :
    ∀ (L : PeriodPair) (z : ℂ), z ∉ L.lattice → weierstrassZeta L (z + L.ω₁) = weierstrassZeta L z + weierstrassEta1 L := by
  intro L z hz
  have h := weierstrassZeta_add_int_comb L hz 1 0
  have harg : z + (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) = z + L.ω₁ := by
    push_cast
    ring
  have hs0 : thetaLogShift L 0 = 0 := by
    simp [thetaLogShift]
  rw [harg, hs0] at h
  rw [h, weierstrassEta1_eq]
  push_cast
  ring

/-- Quasi-periodicity of `weierstrassZeta L` under translation by `L.ω₂`. -/
theorem weierstrassZeta_add_omega2 :
    ∀ (L : PeriodPair) (z : ℂ), z ∉ L.lattice → weierstrassZeta L (z + L.ω₂) = weierstrassZeta L z + weierstrassEta2 L := by
  intro L z hz
  have h := weierstrassZeta_add_int_comb L hz 0 1
  have harg : z + (((0 : ℤ) : ℂ) * L.ω₁ + ((1 : ℤ) : ℂ) * L.ω₂) = z + L.ω₂ := by
    push_cast
    ring
  rw [harg] at h
  rw [h, weierstrassEta2_eq]
  push_cast
  ring

/-- Legendre's relation for the quasi-periods `weierstrassEta1 L` and `weierstrassEta2 L`. -/
theorem legendre_relation :
    ∀ L : PeriodPair, weierstrassEta1 L * L.ω₂ - weierstrassEta2 L * L.ω₁ = if 0 < (L.ω₂ / L.ω₁).im then 2 * Real.pi * Complex.I else -2 * Real.pi * Complex.I := by
  intro L
  have hω₁ := omega1_ne_zero L
  rw [weierstrassEta1_eq, weierstrassEta2_eq]
  unfold thetaLogShift
  dsimp only
  split_ifs <;> push_cast <;> field_simp [hω₁] <;> ring

/-- Legendre's determinant `η₁ * ω₂ - η₂ * ω₁` is nonzero for every `PeriodPair`. -/
theorem legendre_det_ne_zero :
    ∀ L : PeriodPair, weierstrassEta1 L * L.ω₂ - weierstrassEta2 L * L.ω₁ ≠ 0 := by
  intro L
  rw [legendre_relation]
  split_ifs
  · exact Complex.two_pi_I_ne_zero
  · rw [show -2 * (Real.pi : ℂ) * Complex.I = -(2 * Real.pi * Complex.I) by ring]
    exact neg_ne_zero.mpr Complex.two_pi_I_ne_zero

/-- Off `L.lattice`, `ellipticZetaPsi L` equals `ellipticTheta L z ^ 2 * weierstrassZeta L z`. -/
theorem ellipticZetaPsi_of_notMem_lattice :
    ∀ (L : PeriodPair) (z : ℂ), z ∉ L.lattice → ellipticZetaPsi L z = ellipticTheta L z ^ 2 * weierstrassZeta L z := by
  intro L z hz
  classical
  have ht_ne := ellipticTheta_ne_zero_of_notMem_lattice L hz
  unfold ellipticZetaPsi weierstrassZeta
  simp only [hz, ↓reduceIte]
  field_simp [ht_ne]
  ring

/-- Order-two entire growth bound for `ellipticZetaPsi L`. -/
theorem ellipticZetaPsi_growth :
    ∀ L : PeriodPair, ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ, ‖ellipticZetaPsi L z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) := by
  intro L
  obtain ⟨A₁, A₂, hA₁, hA₂, hgrowth⟩ := ellipticTheta_and_ellipticPsi_growth L
  let K : ℝ := ‖Real.pi * Complex.I / L.ω₁‖ + ‖zetaConst L‖
  let C₁ : ℝ := A₁ ^ 2 * Real.exp (2 * A₂) + K * A₁ ^ 2
  let C₂ : ℝ := 3 * A₂ + 1
  have hK : 0 ≤ K := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC₁ : 0 < C₁ := by
    have h1 : 0 < A₁ ^ 2 * Real.exp (2 * A₂) := mul_pos (sq_pos_of_pos hA₁) (Real.exp_pos _)
    have h2 : 0 ≤ K * A₁ ^ 2 := mul_nonneg hK (sq_nonneg _)
    dsimp [C₁]
    linarith
  have hC₂ : 0 < C₂ := by
    dsimp [C₂]
    linarith
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro z
  have hderiv_le : ‖deriv (ellipticTheta L) z‖ ≤ A₁ * Real.exp (2 * A₂ + 2 * A₂ * ‖z‖ ^ 2) := by
    have hsphere : ∀ w ∈ Metric.sphere z 1, ‖ellipticTheta L w‖ ≤ A₁ * Real.exp (2 * A₂ + 2 * A₂ * ‖z‖ ^ 2) := by
      intro w hw
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      have hw_norm : ‖w‖ ≤ 1 + ‖z‖ := by
        calc
          ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ = 1 + ‖z‖ := by rw [hw]
      have hw_sq : ‖w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 := by
        have h1 : ‖w‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
        have h2 : (1 + ‖z‖) ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
        linarith
      have hexp : Real.exp (A₂ * ‖w‖ ^ 2) ≤ Real.exp (2 * A₂ + 2 * A₂ * ‖z‖ ^ 2) := by
        rw [Real.exp_le_exp]
        nlinarith
      exact (hgrowth w).1.trans (mul_le_mul_of_nonneg_left hexp hA₁.le)
    have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1)
      zero_lt_one (differentiable_ellipticTheta L).diffContOnCl hsphere
    simpa only [div_one] using hbound
  have hterm1 : ‖ellipticTheta L z * deriv (ellipticTheta L) z‖ ≤
      A₁ ^ 2 * Real.exp (2 * A₂) * Real.exp (C₂ * ‖z‖ ^ 2) := by
    have hz_th := (hgrowth z).1
    have hmul : ‖ellipticTheta L z * deriv (ellipticTheta L) z‖ ≤
        (A₁ * Real.exp (A₂ * ‖z‖ ^ 2)) * (A₁ * Real.exp (2 * A₂ + 2 * A₂ * ‖z‖ ^ 2)) := by
      rw [Complex.norm_mul]
      exact mul_le_mul hz_th hderiv_le (norm_nonneg _) (mul_nonneg hA₁.le (Real.exp_pos _).le)
    have hexp_eq : (A₁ * Real.exp (A₂ * ‖z‖ ^ 2)) * (A₁ * Real.exp (2 * A₂ + 2 * A₂ * ‖z‖ ^ 2)) =
        A₁ ^ 2 * Real.exp (2 * A₂) * Real.exp (3 * A₂ * ‖z‖ ^ 2) := by
      rw [mul_assoc A₁, ← mul_assoc (Real.exp (A₂ * ‖z‖ ^ 2)), mul_comm (Real.exp (A₂ * ‖z‖ ^ 2)) A₁]
      rw [mul_assoc A₁, ← Real.exp_add]
      have harg : A₂ * ‖z‖ ^ 2 + (2 * A₂ + 2 * A₂ * ‖z‖ ^ 2) = 2 * A₂ + 3 * A₂ * ‖z‖ ^ 2 := by ring
      rw [harg, Real.exp_add]
      ring
    have hexp_le : Real.exp (3 * A₂ * ‖z‖ ^ 2) ≤ Real.exp (C₂ * ‖z‖ ^ 2) := by
      rw [Real.exp_le_exp]
      dsimp [C₂]
      nlinarith [sq_nonneg ‖z‖]
    have hcoeff_nonneg : 0 ≤ A₁ ^ 2 * Real.exp (2 * A₂) := by positivity
    exact hmul.trans (by rw [hexp_eq]; exact mul_le_mul_of_nonneg_left hexp_le hcoeff_nonneg)
  have hterm2 : ‖(Real.pi * Complex.I / L.ω₁ - zetaConst L * z) * ellipticTheta L z ^ 2‖ ≤
      K * A₁ ^ 2 * Real.exp (C₂ * ‖z‖ ^ 2) := by
    have h1_exp : 1 ≤ Real.exp (‖z‖ ^ 2) := Real.one_le_exp (sq_nonneg _)
    have hz_exp : ‖z‖ ≤ Real.exp (‖z‖ ^ 2) := by
      have hsq : ‖z‖ ≤ ‖z‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
      exact hsq.trans (Real.add_one_le_exp (‖z‖ ^ 2))
    have hlin : ‖Real.pi * Complex.I / L.ω₁ - zetaConst L * z‖ ≤ K * Real.exp (‖z‖ ^ 2) := by
      calc
        ‖Real.pi * Complex.I / L.ω₁ - zetaConst L * z‖
            ≤ ‖Real.pi * Complex.I / L.ω₁‖ + ‖zetaConst L * z‖ := norm_sub_le _ _
        _ = ‖Real.pi * Complex.I / L.ω₁‖ * 1 + ‖zetaConst L‖ * ‖z‖ := by rw [Complex.norm_mul, mul_one]
        _ ≤ ‖Real.pi * Complex.I / L.ω₁‖ * Real.exp (‖z‖ ^ 2) +
              ‖zetaConst L‖ * Real.exp (‖z‖ ^ 2) := by gcongr
        _ = K * Real.exp (‖z‖ ^ 2) := by dsimp [K]; ring
    have hth2 : ‖ellipticTheta L z ^ 2‖ ≤ A₁ ^ 2 * Real.exp (2 * A₂ * ‖z‖ ^ 2) := by
      rw [Complex.norm_pow]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hgrowth z).1 2
      have haux : (A₁ * Real.exp (A₂ * ‖z‖ ^ 2)) ^ 2 = A₁ ^ 2 * Real.exp (2 * A₂ * ‖z‖ ^ 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      rwa [haux] at hsq
    have hmul : ‖(Real.pi * Complex.I / L.ω₁ - zetaConst L * z) * ellipticTheta L z ^ 2‖ ≤
        (K * Real.exp (‖z‖ ^ 2)) * (A₁ ^ 2 * Real.exp (2 * A₂ * ‖z‖ ^ 2)) := by
      rw [Complex.norm_mul]
      exact mul_le_mul hlin hth2 (norm_nonneg _) (mul_nonneg hK (Real.exp_pos _).le)
    have hexp_eq : (K * Real.exp (‖z‖ ^ 2)) * (A₁ ^ 2 * Real.exp (2 * A₂ * ‖z‖ ^ 2)) =
        K * A₁ ^ 2 * Real.exp ((2 * A₂ + 1) * ‖z‖ ^ 2) := by
      rw [mul_assoc K, ← mul_assoc (Real.exp (‖z‖ ^ 2)), mul_comm (Real.exp (‖z‖ ^ 2)) (A₁ ^ 2)]
      rw [mul_assoc (A₁ ^ 2), ← Real.exp_add]
      have harg : ‖z‖ ^ 2 + 2 * A₂ * ‖z‖ ^ 2 = (2 * A₂ + 1) * ‖z‖ ^ 2 := by ring
      rw [harg]
      ring
    have hexp_le : Real.exp ((2 * A₂ + 1) * ‖z‖ ^ 2) ≤ Real.exp (C₂ * ‖z‖ ^ 2) := by
      rw [Real.exp_le_exp]
      dsimp [C₂]
      nlinarith [sq_nonneg ‖z‖]
    have hcoeff_nonneg : 0 ≤ K * A₁ ^ 2 := by positivity
    exact hmul.trans (by rw [hexp_eq]; exact mul_le_mul_of_nonneg_left hexp_le hcoeff_nonneg)
  unfold ellipticZetaPsi
  calc
    ‖ellipticTheta L z * deriv (ellipticTheta L) z +
        (Real.pi * Complex.I / L.ω₁ - zetaConst L * z) * ellipticTheta L z ^ 2‖
        ≤ ‖ellipticTheta L z * deriv (ellipticTheta L) z‖ +
          ‖(Real.pi * Complex.I / L.ω₁ - zetaConst L * z) * ellipticTheta L z ^ 2‖ := norm_add_le _ _
    _ ≤ A₁ ^ 2 * Real.exp (2 * A₂) * Real.exp (C₂ * ‖z‖ ^ 2) +
          K * A₁ ^ 2 * Real.exp (C₂ * ‖z‖ ^ 2) := add_le_add hterm1 hterm2
    _ = C₁ * Real.exp (C₂ * ‖z‖ ^ 2) := by dsimp [C₁]; ring

/-- Control theorem showing `weierstrassZeta L` has a pole at `0` and is not continuous at `0`. -/
theorem o3_weierstrassZeta_not_continuousAt_zero :
    ∀ L : PeriodPair, ¬ ContinuousAt (weierstrassZeta L) 0 := by
  intro L hc
  have h0 : weierstrassZeta L 0 = 0 := by
    classical
    simp [weierstrassZeta, zero_mem]
  have h1 : Tendsto (weierstrassZeta L) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (𝓝 0) := by
    have hcont := hc.tendsto
    rw [h0] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have h2 := weierstrassZeta_sub_inv_tendsto_zero L
  have hinv : Tendsto (fun z : ℂ => 1 / z) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (𝓝 0) := by
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr fun z => ?_
    ring
  have hev1 : ∀ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, dist ((1 : ℂ) / z) 0 < 1 :=
    hinv.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
  have hev2 : ∀ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, dist z 0 < 1 :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
  have hev3 : ∀ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z, hinv_lt, hz_lt, hz0⟩ := (hev1.and (hev2.and hev3)).exists
  rw [dist_zero_right] at hinv_lt hz_lt
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hinv_eq : ‖(1 : ℂ) / z‖ = 1 / ‖z‖ := by
    rw [norm_div, norm_one]
  rw [hinv_eq, div_lt_one hpos] at hinv_lt
  linarith

end

end PiTower.Round8WeierstrassZetaAndLegendre
