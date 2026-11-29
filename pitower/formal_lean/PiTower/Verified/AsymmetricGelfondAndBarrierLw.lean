import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import PiTower.Verified.SylvesterResultantAndGelfond
import PiTower.Verified.BarrierModelsSatisfyAil

/-!
# R5.11b: asymmetric bilinear `(δ, τ)` Gel'fond criterion, and Lindemann–Weierstrass on both
height-4 exponential-field barrier models

## Part I: asymmetric Gel'fond criterion

`SylvesterResultantAndGelfond` proves Gel'fond's criterion with one size sequence `σ_N` and
threshold `exp(-K σ_N²)`. Its coprime lower bound has exponent `α t(A) t(B)` with
`t = deg + log M`, which is not bilinear in `(deg, t)`. This part keeps degree and size apart.

* `coprime_max_eval_ge_exp_neg_bilinear`: for coprime `A, B ∈ ℤ[X]` of positive degree,
  `max(|A(ω)|, |B(ω)|) ≥ exp(-α (deg A · t(B) + deg B · t(A)))`, `α = gelfondConst ω`.
  Proof: the public evaluation-transfer bound `norm_resultant_int_le_eval`, `|Res| ≥ 1`,
  `‖·‖₂ ≤ exp t`, and `m + n ≤ m t(B) + n t(A)`.
* `exists_irreducible_dvd_eval_le_exp_neg_weight`: with the additive weight
  `w(G) = a deg G + b t(G)` (`b ≥ 0`), if `|P(ω)| ≤ exp(-w(P))` then some primitive irreducible
  `Q ∣ P` has `|Q(ω)| ≤ exp(-w(Q))`. Induction on `P = Q^e B`: if `|Q(ω)| > exp(-w(Q))`, then
  `|B(ω)| ≤ exp(-w(B))` because `w(P) = e w(Q) + w(B)`. No dyadic grouping is needed.
* `gelfond_criterion_asymmetric`: let `δ, τ > 0` be monotone with `δ_{N+1} ≤ C δ_N`,
  `τ_{N+1} ≤ C τ_N` (`C ≥ 1`) and `τ → ∞`. If `P_N ≠ 0`, `deg P_N ≤ δ_N`, `t(P_N) ≤ τ_N` and
  `|P_N(ω)| ≤ exp(-K δ_N τ_N)` with `K > 2 α C`, then some primitive irreducible `Q` has
  `Q(ω) = 0`; in particular `ω` is algebraic. Proof: take `a = K τ_N / 2`, `b = K δ_N / 2`, so
  `w(P_N) ≤ K δ_N τ_N`. The extracted `Q_N` satisfy
  `deg Q_N · t(Q_{N+1}) + deg Q_{N+1} · t(Q_N) ≤ C (τ_N deg Q_N + δ_N t(Q_N))` and
  `≤ τ_{N+1} deg Q_{N+1} + δ_{N+1} t(Q_{N+1})`. So consecutive factors cannot be coprime, hence
  they are associated, hence `|Q_0(ω)| ≤ exp(-K τ_N / 2) → 0`.
* Corollaries: `gelfond_criterion_asymmetric_eventually`; the symmetric case `δ = τ = σ`
  (`gelfond_criterion_symmetric_of_asymmetric`, threshold `2 α C`, against `α (C + 1/2)` in
  `gelfond_criterion_mahler`); and the `(N + 1, (N + 1)²)` case with cubic exponent
  `exp(-K (N+1)³)`, `K > 8 α` (`gelfond_criterion_linear_degree_quadratic_size`).
* O3: `o3_asymmetric_threshold_constant_necessary`. At `K = 1/10`, with `δ_N = N + 2`,
  `τ_N = 2 (N+2)²`, every other hypothesis holds for the transcendental `liouvilleNumber 2`
  (pigeonhole polynomials), so a positive threshold on `K` is necessary.
  `asymmetric_threshold_eventually_weaker` is the elementary comparison
  `exp(-K' (N+1)⁴) < exp(-K (N+1)³)` for large `N`.

  No sequence with non-zero values separates the two criteria: once either applies, `ω` is
  algebraic. The gain is only in the hypothesis (`δ τ` against `max(δ, τ)²`).

## Part II: Lindemann–Weierstrass on the `T4.2` and `R4.1b` barrier models

* `SatisfiesLW` / `SatisfiesLWOverQBar`: for `ℚ`-independent algebraic `a`, the family `E ∘ a`
  is algebraically independent over `ℚ` (resp. over `ℚ̄ = algebraicClosure ℚ K`).
* `satisfiesLWOverQBar_of_predim_avoiding_subspace` is the dual of the AIL master lemma.
  Hypotheses: `E` is a homomorphism, some element of `D₀` is transcendental, and
  `δ_{ℚ̄}(V) ≥ 0` whenever `¬ D₀ ≤ V`. Then `V = span_ℚ a ⊆ ℚ̄`, so `¬ D₀ ≤ V`. Every `E v`
  (`v ∈ V`) is algebraic over `ℚ̄(E ∘ a)` (span induction with `E(q x)^den = E(x)^num`).
  `ℚ̄(V ∪ E V)` is algebraic over `ℚ̄(E ∘ a)`, so `n ≤ trdeg` makes `E ∘ a` a transcendence basis.
* `t4_2_barrier_lw_and_schanuel_four`, `r4_1b_barrier_lw_and_schanuel_two`: the barrier data plus
  LW over `ℚ̄` and `ℚ`, the full AIL suite, and `SatisfiesSchanuelPredimUpTo K E k` (Zilber's
  subspace form of Schanuel, `δ(V) ≥ 0` for `dim V ≤ k`) for `k = 4`, resp. `k = 2`. It holds
  because `dim V < dim D₀` forces `¬ D₀ ≤ V`. For `T4.2`, `δ(D₀) < 0` with `dim D₀ = 5`
  (`ExponentialFieldBarrier.w_t4_2_proper_subspace`), so the bound `k = 4` is sharp: the
  `k`-dimensional subspace form of Schanuel over `ℚ̄` for `k ≤ 4` cannot refute `^4 π = N`.
  The variable form `trdeg ℚ̄(x, E x) ≥ k` is not derived here.
  Anchors: `T4.2` uses `y 0 = i_K π_K`; `R4.1b` uses `t 0 = λ` if `λ` is transcendental, and
  otherwise `t 2 = γ λ`.
* O3: `o3_lw_transcendental_anchor_necessary` (`(ℚ, E = 1)`, `D₀ = ⊤`).

## O5 (dated check 2026-11-29)
Pinned Mathlib `fc4f59e5`: no Gel'fond criterion, Schanuel, Zilber or predimension material.
Repository: no prior `SatisfiesLW` and no asymmetric criterion.
Background sources: A. O. Gel'fond, *Transcendental and Algebraic Numbers* (1952); M. Waldschmidt,
*Nombres transcendants*, LNM 402 (1974), ch. 5; B. Zilber, Ann. Pure Appl. Logic 132 (2005);
J. Kirby, Bull. LMS 42 (2010). The proofs here were written from scratch, and the threshold
`2 α C` is the one they give. The hypotheses were not compared with Waldschmidt's text in this
session.
-/

namespace PiTower.AsymmetricGelfondAndBarrierLw

open scoped Polynomial
open Polynomial Filter
open PiTower.SylvesterResultantAndGelfond

/-! ## Part I: asymmetric bilinear Gel'fond criterion -/

/-- **Bilinear coprime evaluation lower bound.** For coprime `A, B ∈ ℤ[X]` of positive degree,
`exp(-α (deg A · t(B) + deg B · t(A))) ≤ max(|A(ω)|, |B(ω)|)` with `α = gelfondConst ω` and
`t = polySizeInt = deg + log M`. -/
theorem coprime_max_eval_ge_exp_neg_bilinear {A B : ℤ[X]} (hA : 1 ≤ A.natDegree)
    (hB : 1 ≤ B.natDegree)
    (hcop : IsCoprime (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ))) (ω : ℂ) :
    Real.exp (-(gelfondConst ω *
        ((A.natDegree : ℝ) * polySizeInt B + (B.natDegree : ℝ) * polySizeInt A))) ≤
      max ‖aeval ω A‖ ‖aeval ω B‖ := by
  have hA0 : A ≠ 0 := fun h => by simp [h] at hA
  have hB0 : B ≠ 0 := fun h => by simp [h] at hB
  set m : ℕ := A.natDegree
  set n : ℕ := B.natDegree
  set tA : ℝ := polySizeInt A
  set tB : ℝ := polySizeInt B
  set W : ℝ := max 1 ‖ω‖
  have hW1 : 1 ≤ W := le_max_left 1 ‖ω‖
  have hWpos : 0 < W := lt_of_lt_of_le one_pos hW1
  have hl2A1 : 1 ≤ polyL2Int A := one_le_polyL2Int_of_ne_zero hA0
  have hl2B1 : 1 ≤ polyL2Int B := one_le_polyL2Int_of_ne_zero hB0
  have hl2A : polyL2Int A ≤ Real.exp tA := polyL2Int_le_exp_polySizeInt hA0
  have hl2B : polyL2Int B ≤ Real.exp tB := polyL2Int_le_exp_polySizeInt hB0
  have htA_deg : (m : ℝ) ≤ tA := natDegree_le_polySizeInt_of_ne_zero hA0
  have htB_deg : (n : ℝ) ≤ tB := natDegree_le_polySizeInt_of_ne_zero hB0
  have hres1 : (1 : ℝ) ≤ ‖((A.resultant B : ℤ) : ℂ)‖ :=
    one_le_norm_resultant_int_of_isCoprime hcop
  have hev := norm_resultant_int_le_eval A B le_rfl le_rfl (by omega) ω
  have hmn_exp : (m : ℝ) + (n : ℝ) ≤ Real.exp ((m : ℝ) + (n : ℝ)) := by
    linarith [Real.add_one_le_exp ((m : ℝ) + (n : ℝ))]
  have hWn : W ^ (n - 1) ≤ W ^ (m + n) := pow_le_pow_right₀ hW1 (by omega)
  have hWm : W ^ (m - 1) ≤ W ^ (m + n) := pow_le_pow_right₀ hW1 (by omega)
  have hLA_pow : polyL2Int A ^ (n - 1) ≤ polyL2Int A ^ n :=
    pow_le_pow_right₀ hl2A1 (Nat.sub_le n 1)
  have hLB_pow : polyL2Int B ^ (m - 1) ≤ polyL2Int B ^ m :=
    pow_le_pow_right₀ hl2B1 (Nat.sub_le m 1)
  have hterm1 :
      (n : ℝ) * W ^ (n - 1) * polyL2Int A ^ (n - 1) * polyL2Int B ^ m * ‖aeval ω A‖ ≤
      (n : ℝ) * (W ^ (m + n) * polyL2Int A ^ n * polyL2Int B ^ m) *
        max ‖aeval ω A‖ ‖aeval ω B‖ := by
    have h1 : W ^ (n - 1) * polyL2Int A ^ (n - 1) * polyL2Int B ^ m ≤
        W ^ (m + n) * polyL2Int A ^ n * polyL2Int B ^ m := by
      have h0 : W ^ (n - 1) * polyL2Int A ^ (n - 1) ≤ W ^ (m + n) * polyL2Int A ^ n :=
        mul_le_mul hWn hLA_pow (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h0 (by positivity)
    calc (n : ℝ) * W ^ (n - 1) * polyL2Int A ^ (n - 1) * polyL2Int B ^ m * ‖aeval ω A‖
        = (n : ℝ) * (W ^ (n - 1) * polyL2Int A ^ (n - 1) * polyL2Int B ^ m) * ‖aeval ω A‖ := by
          ring
      _ ≤ (n : ℝ) * (W ^ (m + n) * polyL2Int A ^ n * polyL2Int B ^ m) *
            max ‖aeval ω A‖ ‖aeval ω B‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)) (le_max_left _ _)
            (norm_nonneg _) (by positivity)
  have hterm2 :
      (m : ℝ) * W ^ (m - 1) * polyL2Int A ^ n * polyL2Int B ^ (m - 1) * ‖aeval ω B‖ ≤
      (m : ℝ) * (W ^ (m + n) * polyL2Int A ^ n * polyL2Int B ^ m) *
        max ‖aeval ω A‖ ‖aeval ω B‖ := by
    have h1 : W ^ (m - 1) * polyL2Int A ^ n * polyL2Int B ^ (m - 1) ≤
        W ^ (m + n) * polyL2Int A ^ n * polyL2Int B ^ m := by
      have h0 : W ^ (m - 1) * polyL2Int A ^ n ≤ W ^ (m + n) * polyL2Int A ^ n :=
        mul_le_mul_of_nonneg_right hWm (by positivity)
      exact mul_le_mul h0 hLB_pow (by positivity) (by positivity)
    calc (m : ℝ) * W ^ (m - 1) * polyL2Int A ^ n * polyL2Int B ^ (m - 1) * ‖aeval ω B‖
        = (m : ℝ) * (W ^ (m - 1) * polyL2Int A ^ n * polyL2Int B ^ (m - 1)) * ‖aeval ω B‖ := by
          ring
      _ ≤ (m : ℝ) * (W ^ (m + n) * polyL2Int A ^ n * polyL2Int B ^ m) *
            max ‖aeval ω A‖ ‖aeval ω B‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)) (le_max_right _ _)
            (norm_nonneg _) (by positivity)
  have hcombined :
      (1 : ℝ) ≤ ((m : ℝ) + (n : ℝ)) * (W ^ (m + n) * polyL2Int A ^ n * polyL2Int B ^ m) *
        max ‖aeval ω A‖ ‖aeval ω B‖ := by
    calc (1 : ℝ) ≤ ‖((A.resultant B : ℤ) : ℂ)‖ := hres1
      _ ≤ (n : ℝ) * W ^ (n - 1) * polyL2Int A ^ (n - 1) * polyL2Int B ^ m * ‖aeval ω A‖ +
          (m : ℝ) * W ^ (m - 1) * polyL2Int A ^ n * polyL2Int B ^ (m - 1) * ‖aeval ω B‖ := hev
      _ ≤ (n : ℝ) * (W ^ (m + n) * polyL2Int A ^ n * polyL2Int B ^ m) *
            max ‖aeval ω A‖ ‖aeval ω B‖ +
          (m : ℝ) * (W ^ (m + n) * polyL2Int A ^ n * polyL2Int B ^ m) *
            max ‖aeval ω A‖ ‖aeval ω B‖ := add_le_add hterm1 hterm2
      _ = ((m : ℝ) + (n : ℝ)) * (W ^ (m + n) * polyL2Int A ^ n * polyL2Int B ^ m) *
            max ‖aeval ω A‖ ‖aeval ω B‖ := by ring
  set Bil : ℝ := (m : ℝ) * tB + (n : ℝ) * tA
  have hpref :
      ((m : ℝ) + (n : ℝ)) * (W ^ (m + n) * polyL2Int A ^ n * polyL2Int B ^ m) ≤
        Real.exp (gelfondConst ω * Bil) := by
    have hWexp : W ^ (m + n) = Real.exp (((m : ℝ) + (n : ℝ)) * Real.log W) := by
      conv_lhs => rw [← Real.exp_log hWpos]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hAexp : polyL2Int A ^ n ≤ Real.exp ((n : ℝ) * tA) := by
      calc polyL2Int A ^ n ≤ (Real.exp tA) ^ n := pow_le_pow_left₀ (polyL2_nonneg _ _) hl2A n
        _ = Real.exp ((n : ℝ) * tA) := (Real.exp_nat_mul tA n).symm
    have hBexp : polyL2Int B ^ m ≤ Real.exp ((m : ℝ) * tB) := by
      calc polyL2Int B ^ m ≤ (Real.exp tB) ^ m := pow_le_pow_left₀ (polyL2_nonneg _ _) hl2B m
        _ = Real.exp ((m : ℝ) * tB) := (Real.exp_nat_mul tB m).symm
    have hprod_le :
        ((m : ℝ) + (n : ℝ)) * (W ^ (m + n) * polyL2Int A ^ n * polyL2Int B ^ m) ≤
        Real.exp ((m : ℝ) + (n : ℝ)) *
          (Real.exp (((m : ℝ) + (n : ℝ)) * Real.log W) * Real.exp ((n : ℝ) * tA) *
            Real.exp ((m : ℝ) * tB)) := by
      refine mul_le_mul hmn_exp ?_ (by positivity) (by positivity)
      rw [hWexp]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hAexp (by positivity)) hBexp
        (by positivity) (by positivity)
    refine hprod_le.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hA
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hB
    have hlogW : 0 ≤ Real.log W := Real.log_nonneg hW1
    have hmtB : (m : ℝ) ≤ (m : ℝ) * tB := by nlinarith
    have hntA : (n : ℝ) ≤ (n : ℝ) * tA := by nlinarith
    have hBil0 : 0 ≤ Bil := by simp only [Bil]; nlinarith
    have hlogB : ((m : ℝ) + (n : ℝ)) * Real.log W ≤ Bil * Real.log W :=
      mul_le_mul_of_nonneg_right (by simp only [Bil]; linarith) hlogW
    unfold gelfondConst
    simp only [Bil] at hlogB hBil0 ⊢
    nlinarith
  have h1_le : (1 : ℝ) ≤ Real.exp (gelfondConst ω * Bil) * max ‖aeval ω A‖ ‖aeval ω B‖ :=
    hcombined.trans (mul_le_mul_of_nonneg_right hpref (le_trans (norm_nonneg _) (le_max_left _ _)))
  have hmul := mul_le_mul_of_nonneg_left h1_le (Real.exp_pos (-(gelfondConst ω * Bil))).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- Weight `w_{a,b}(G) = a * deg G + b * t(G)`. -/
noncomputable def polyWeight (a b : ℝ) (G : ℤ[X]) : ℝ :=
  a * (G.natDegree : ℝ) + b * polySizeInt G

/-- `polyWeight a b` is additive on products of non-zero polynomials. -/
theorem polyWeight_mul (a b : ℝ) {F G : ℤ[X]} (hF : F ≠ 0) (hG : G ≠ 0) :
    polyWeight a b (F * G) = polyWeight a b F + polyWeight a b G := by
  unfold polyWeight
  rw [Polynomial.natDegree_mul hF hG, polySizeInt_mul hF hG]
  push_cast
  ring

/-- `polyWeight a b (F ^ e) = e * polyWeight a b F`. -/
theorem polyWeight_pow (a b : ℝ) {F : ℤ[X]} (hF : F ≠ 0) (e : ℕ) :
    polyWeight a b (F ^ e) = (e : ℝ) * polyWeight a b F := by
  unfold polyWeight
  rw [Polynomial.natDegree_pow, polySizeInt_pow hF]
  push_cast
  ring

/-- A primitive constant integer polynomial is `±1`: it evaluates to norm `1` and has size `0`. -/
theorem norm_aeval_eq_one_and_polySizeInt_eq_zero_of_isPrimitive_natDegree_eq_zero {B : ℤ[X]}
    (hB : B.IsPrimitive) (hB0 : B.natDegree = 0) (ω : ℂ) :
    ‖aeval ω B‖ = 1 ∧ polySizeInt B = 0 := by
  have hBC : B = C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB0
  have hBu : IsUnit (B.coeff 0) := hB (B.coeff 0) (by rw [← hBC])
  have hBabs : ‖((B.coeff 0 : ℤ) : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp hBu with h1 | hm1
    · simp [h1]
    · simp [hm1]
  constructor
  · rw [hBC, aeval_C]
    simpa using hBabs
  · have hB_mahler1 : polyMahlerInt B = 1 := by
      unfold polyMahlerInt
      rw [hBC, Polynomial.map_C, Polynomial.mahlerMeasure_const]
      simpa using hBabs
    unfold polySizeInt
    rw [hB0, hB_mahler1]
    simp

/-- **Weighted irreducible-factor extraction.** -/
theorem exists_irreducible_dvd_eval_le_exp_neg_weight (ω : ℂ) {a b : ℝ} (hb : 0 ≤ b) {P : ℤ[X]} (hP0 : P ≠ 0) (hdeg : 1 ≤ P.natDegree)
    (hsmall : ‖aeval ω P‖ ≤ Real.exp (-polyWeight a b P)) :
    ∃ Q : ℤ[X], Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ 1 ≤ Q.natDegree ∧
      Q ∣ P ∧ ‖aeval ω Q‖ ≤ Real.exp (-polyWeight a b Q) := by
  suffices hprim : ∀ n : ℕ, ∀ F : ℤ[X], F.natDegree = n → F.IsPrimitive → 1 ≤ F.natDegree →
      ‖aeval ω F‖ ≤ Real.exp (-polyWeight a b F) →
      ∃ Q : ℤ[X], Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
        1 ≤ Q.natDegree ∧ Q ∣ F ∧ ‖aeval ω Q‖ ≤ Real.exp (-polyWeight a b Q) by
    have hP_eq : C P.content * P.primPart = P := P.eq_C_content_mul_primPart.symm
    have hcont_ne : P.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hP0
    have hcont_ge1 : (1 : ℝ) ≤ ‖((P.content : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hcont_ne
    have hnorm_le : ‖aeval ω P.primPart‖ ≤ ‖aeval ω P‖ := by
      have hev : aeval ω P = ((P.content : ℤ) : ℂ) * aeval ω P.primPart := by
        conv_lhs => rw [← hP_eq]
        rw [map_mul, aeval_C]
        rfl
      rw [hev, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hcont_ge1
    have hw_le : polyWeight a b P.primPart ≤ polyWeight a b P := by
      unfold polyWeight
      rw [P.natDegree_primPart]
      have := polySizeInt_primPart_le hP0
      nlinarith
    obtain ⟨Q, hQp, hQi, hQd, hQdvd, hQb⟩ :=
      hprim _ P.primPart rfl P.isPrimitive_primPart (by rw [P.natDegree_primPart]; exact hdeg)
        (hnorm_le.trans (hsmall.trans (Real.exp_le_exp.mpr (by linarith))))
    exact ⟨Q, hQp, hQi, hQd, hQdvd.trans (Polynomial.primPart_dvd P), hQb⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hn hF_prim hF_deg hF_small
    obtain ⟨Q, B, e, hQ_prim, hQ_irr, hQ_deg, he1, hB_prim, hFB, -⟩ :=
      exists_primitive_irreducible_primary_split hF_prim hF_deg
    have hQ0 : Q ≠ 0 := hQ_prim.ne_zero
    have hB0 : B ≠ 0 := hB_prim.ne_zero
    have hQe0 : Q ^ e ≠ 0 := pow_ne_zero e hQ0
    have hQdvdF : Q ∣ F := (dvd_pow_self Q (by omega)).trans ⟨B, hFB⟩
    by_cases hQ : ‖aeval ω Q‖ ≤ Real.exp (-polyWeight a b Q)
    · exact ⟨Q, hQ_prim, hQ_irr, hQ_deg, hQdvdF, hQ⟩
    · push Not at hQ
      have hwF : polyWeight a b F = (e : ℝ) * polyWeight a b Q + polyWeight a b B := by
        rw [hFB, polyWeight_mul a b hQe0 hB0, polyWeight_pow a b hQ0]
      have hevF : ‖aeval ω F‖ = ‖aeval ω Q‖ ^ e * ‖aeval ω B‖ := by
        rw [hFB, map_mul, map_pow, norm_mul, norm_pow]
      have hQe_gt : Real.exp (-((e : ℝ) * polyWeight a b Q)) < ‖aeval ω Q‖ ^ e := by
        have h := pow_lt_pow_left₀ hQ (Real.exp_pos _).le (by omega : e ≠ 0)
        rwa [← Real.exp_nat_mul, mul_neg] at h
      by_cases hB_deg0 : B.natDegree = 0
      · exfalso
        obtain ⟨hBev, hBsize⟩ :=
          norm_aeval_eq_one_and_polySizeInt_eq_zero_of_isPrimitive_natDegree_eq_zero hB_prim
            hB_deg0 ω
        have hwB : polyWeight a b B = 0 := by
          unfold polyWeight
          rw [hB_deg0, hBsize]
          simp
        rw [hevF, hBev, mul_one, hwF, hwB, add_zero] at hF_small
        linarith
      · have hB_deg : 1 ≤ B.natDegree := by omega
        have hQe_pos : 0 < ‖aeval ω Q‖ ^ e := lt_of_le_of_lt (Real.exp_pos _).le hQe_gt
        have hB_small : ‖aeval ω B‖ ≤ Real.exp (-polyWeight a b B) := by
          have h1 : ‖aeval ω Q‖ ^ e * ‖aeval ω B‖ ≤
              Real.exp (-((e : ℝ) * polyWeight a b Q)) * Real.exp (-polyWeight a b B) := by
            rw [← hevF, ← Real.exp_add]
            refine hF_small.trans (le_of_eq ?_)
            rw [hwF]
            ring_nf
          have h2 : Real.exp (-((e : ℝ) * polyWeight a b Q)) * Real.exp (-polyWeight a b B) ≤
              ‖aeval ω Q‖ ^ e * Real.exp (-polyWeight a b B) :=
            mul_le_mul_of_nonneg_right hQe_gt.le (Real.exp_pos _).le
          exact le_of_mul_le_mul_left (h1.trans h2) hQe_pos
        have hB_lt : B.natDegree < n := by
          have hsum : F.natDegree = (Q ^ e).natDegree + B.natDegree := by
            rw [hFB, Polynomial.natDegree_mul hQe0 hB0]
          have : 1 ≤ (Q ^ e).natDegree := by
            rw [Polynomial.natDegree_pow]
            nlinarith
          omega
        obtain ⟨Q', hQ'p, hQ'i, hQ'd, hQ'dvd, hQ'b⟩ :=
          ih B.natDegree hB_lt B rfl hB_prim hB_deg hB_small
        exact ⟨Q', hQ'p, hQ'i, hQ'd, hQ'dvd.trans ⟨Q ^ e, by rw [hFB, mul_comm]⟩, hQ'b⟩

/-- A root of a non-zero integer polynomial is algebraic over `ℚ`. -/
theorem isAlgebraic_of_aeval_int_eq_zero {ω : ℂ} {Q : ℤ[X]} (hQ : Q ≠ 0)
    (heval : aeval ω Q = 0) : IsAlgebraic ℚ ω := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  refine ⟨Q.map (Int.castRingHom ℚ), (Polynomial.map_eq_zero_iff hinj).not.mpr hQ, ?_⟩
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
  exact heval

/-- Two primitive integer polynomials, irreducible over `ℚ` and not coprime over `ℚ`, are
associated in `ℤ[X]` and so have the same absolute value at every `ω`. -/
theorem norm_aeval_eq_of_primitive_irreducible_not_isCoprime' {Q₁ Q₂ : ℤ[X]}
    (hQ₁p : Q₁.IsPrimitive) (hQ₂p : Q₂.IsPrimitive)
    (hQ₁i : Irreducible (Q₁.map (Int.castRingHom ℚ)))
    (hQ₂i : Irreducible (Q₂.map (Int.castRingHom ℚ)))
    (hnotcop : ¬ IsCoprime (Q₁.map (Int.castRingHom ℚ)) (Q₂.map (Int.castRingHom ℚ)))
    (ω : ℂ) : ‖aeval ω Q₁‖ = ‖aeval ω Q₂‖ := by
  have hdvd12Q : Q₁.map (Int.castRingHom ℚ) ∣ Q₂.map (Int.castRingHom ℚ) := by
    by_contra hndvd
    exact hnotcop (hQ₁i.coprime_iff_not_dvd.mpr hndvd)
  have hassocQ : Associated (Q₁.map (Int.castRingHom ℚ)) (Q₂.map (Int.castRingHom ℚ)) :=
    hQ₁i.associated_of_dvd hQ₂i hdvd12Q
  have hdvd12Z : Q₁ ∣ Q₂ :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q₁ Q₂ hQ₁p).mpr hdvd12Q
  have hdvd21Z : Q₂ ∣ Q₁ :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q₂ Q₁ hQ₂p).mpr hassocQ.symm.dvd
  rcases associated_of_dvd_dvd hdvd12Z hdvd21Z with ⟨u, hu⟩
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have huC : (u : ℤ[X]) = C ((u : ℤ[X]).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
  have hc_unit : IsUnit ((u : ℤ[X]).coeff 0) := by
    have h1 : IsUnit (C ((u : ℤ[X]).coeff 0)) := by rw [← huC]; exact u.isUnit
    exact Polynomial.isUnit_C.mp h1
  have hc_norm : ‖algebraMap ℤ ℂ ((u : ℤ[X]).coeff 0)‖ = 1 := by
    rcases Int.isUnit_iff.mp hc_unit with h | h <;> simp [h]
  rw [← hu, huC, map_mul, norm_mul, aeval_C, hc_norm, mul_one]

/-- **Asymmetric bilinear `(δ, τ)` Gel'fond criterion.** -/
theorem gelfond_criterion_asymmetric {ω : ℂ} {P : ℕ → ℤ[X]} {δ τ : ℕ → ℝ} {C K : ℝ}
    (hC : 1 ≤ C) (hK : 2 * gelfondConst ω * C < K)
    (hδ_pos : ∀ N, 0 < δ N) (hτ_pos : ∀ N, 0 < τ N)
    (hδ_mono : Monotone δ) (hτ_mono : Monotone τ)
    (hδ_step : ∀ N, δ (N + 1) ≤ C * δ N) (hτ_step : ∀ N, τ (N + 1) ≤ C * τ N)
    (hτ_top : Tendsto τ atTop atTop)
    (hP_ne : ∀ N, P N ≠ 0)
    (hP_deg : ∀ N, ((P N).natDegree : ℝ) ≤ δ N)
    (hP_size : ∀ N, polySizeInt (P N) ≤ τ N)
    (hP_eval : ∀ N, ‖aeval ω (P N)‖ ≤ Real.exp (-K * δ N * τ N)) :
    (∃ Q : ℤ[X], Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ aeval ω Q = 0) ∧
      IsAlgebraic ℚ ω := by
  have hα : 0 < gelfondConst ω := gelfondConst_pos ω
  have hK_pos : 0 < K := by nlinarith
  -- every `P N` is non-constant
  have hdeg_pos : ∀ N, 1 ≤ (P N).natDegree := by
    intro N
    by_contra h0
    have hd0 : (P N).natDegree = 0 := by omega
    have hCeq : P N = Polynomial.C ((P N).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : (P N).coeff 0 ≠ 0 := by
      intro hz
      exact hP_ne N (by rw [hCeq, hz, C_0])
    have hge1 : (1 : ℝ) ≤ ‖aeval ω (P N)‖ := by
      rw [hCeq, aeval_C]
      change (1 : ℝ) ≤ ‖(((P N).coeff 0 : ℤ) : ℂ)‖
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hc0
    have hlt : Real.exp (-K * δ N * τ N) < 1 := by
      rw [Real.exp_lt_one_iff]
      have := mul_pos (mul_pos hK_pos (hδ_pos N)) (hτ_pos N)
      linarith
    linarith [hP_eval N]
  -- extract an irreducible factor `Q N` of every `P N`
  have hext : ∀ N, ∃ Q : ℤ[X], Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
      1 ≤ Q.natDegree ∧ Q ∣ P N ∧
      ‖aeval ω Q‖ ≤ Real.exp (-polyWeight (K / 2 * τ N) (K / 2 * δ N) Q) := by
    intro N
    refine exists_irreducible_dvd_eval_le_exp_neg_weight ω (by positivity [hδ_pos N])
      (hP_ne N) (hdeg_pos N) ((hP_eval N).trans (Real.exp_le_exp.mpr ?_))
    unfold polyWeight
    have h1 := mul_le_mul_of_nonneg_left (hP_deg N) (by positivity [hτ_pos N] : 0 ≤ K / 2 * τ N)
    have h2 := mul_le_mul_of_nonneg_left (hP_size N) (by positivity [hδ_pos N] : 0 ≤ K / 2 * δ N)
    nlinarith
  choose Q hQp hQi hQd hQdvd hQb using hext
  have hQ0 : ∀ N, Q N ≠ 0 := fun N => (hQp N).ne_zero
  have hQdeg : ∀ N, ((Q N).natDegree : ℝ) ≤ δ N := fun N =>
    (Nat.cast_le.mpr (Polynomial.natDegree_le_of_dvd (hQdvd N) (hP_ne N))).trans (hP_deg N)
  have hQsize : ∀ N, polySizeInt (Q N) ≤ τ N := fun N =>
    (polySizeInt_le_of_dvd (hP_ne N) (hQdvd N)).trans (hP_size N)
  -- consecutive factors are never coprime
  have hnotcop : ∀ N, ¬ IsCoprime ((Q N).map (Int.castRingHom ℚ))
      ((Q (N + 1)).map (Int.castRingHom ℚ)) := by
    intro N hcop
    have hlow := coprime_max_eval_ge_exp_neg_bilinear (hQd N) (hQd (N + 1)) hcop ω
    set α := gelfondConst ω
    set m : ℝ := ((Q N).natDegree : ℝ)
    set n : ℝ := ((Q (N + 1)).natDegree : ℝ)
    set t : ℝ := polySizeInt (Q N)
    set t' : ℝ := polySizeInt (Q (N + 1))
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (hQd N)
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (hQd (N + 1))
    have ht0 : 0 ≤ t := polySizeInt_nonneg_of_ne_zero (hQ0 N)
    have ht'0 : 0 ≤ t' := polySizeInt_nonneg_of_ne_zero (hQ0 (N + 1))
    have hm := hQdeg N
    have hn := hQdeg (N + 1)
    have ht := hQsize N
    have ht' := hQsize (N + 1)
    have hδN := hδ_pos N
    have hτN := hτ_pos N
    have hδm := hδ_mono (Nat.le_succ N)
    have hτm := hτ_mono (Nat.le_succ N)
    have hδs := hδ_step N
    have hτs := hτ_step N
    set Bil := m * t' + n * t
    -- `Bil ≤ C (m τ_N + t δ_N)` and `Bil ≤ n τ_{N+1} + t' δ_{N+1}`
    have hB1 : Bil ≤ C * (m * τ N + t * δ N) := by
      have e1 : m * t' ≤ m * (C * τ N) := mul_le_mul_of_nonneg_left (ht'.trans hτs) (by linarith)
      have e2 : n * t ≤ (C * δ N) * t := mul_le_mul_of_nonneg_right (hn.trans hδs) ht0
      simp only [Bil]
      nlinarith
    have hB2 : Bil ≤ n * τ (N + 1) + t' * δ (N + 1) := by
      have e1 : m * t' ≤ δ (N + 1) * t' := mul_le_mul_of_nonneg_right (hm.trans hδm) ht'0
      have e2 : n * t ≤ n * τ (N + 1) := mul_le_mul_of_nonneg_left (ht.trans hτm) (by linarith)
      simp only [Bil]
      linarith
    have hX1pos : 0 < m * τ N + t * δ N := by nlinarith
    have hX2pos : 0 < n * τ (N + 1) + t' * δ (N + 1) := by
      have : 0 < τ (N + 1) := hτ_pos (N + 1)
      have : 0 < δ (N + 1) := hδ_pos (N + 1)
      nlinarith
    have hlt1 : α * Bil < K / 2 * τ N * m + K / 2 * δ N * t := by
      have h1 : α * Bil ≤ α * C * (m * τ N + t * δ N) := by
        have := mul_le_mul_of_nonneg_left hB1 hα.le
        linarith
      have h2 : α * C * (m * τ N + t * δ N) < K / 2 * (m * τ N + t * δ N) :=
        mul_lt_mul_of_pos_right (by linarith) hX1pos
      nlinarith
    have hlt2 : α * Bil < K / 2 * τ (N + 1) * n + K / 2 * δ (N + 1) * t' := by
      have h1 : α * Bil ≤ α * (n * τ (N + 1) + t' * δ (N + 1)) :=
        mul_le_mul_of_nonneg_left hB2 hα.le
      have h2 : α * (n * τ (N + 1) + t' * δ (N + 1)) <
          K / 2 * (n * τ (N + 1) + t' * δ (N + 1)) :=
        mul_lt_mul_of_pos_right (by nlinarith) hX2pos
      nlinarith
    have hQ1 : ‖aeval ω (Q N)‖ < Real.exp (-(α * Bil)) :=
      (hQb N).trans_lt (Real.exp_lt_exp.mpr (by unfold polyWeight; linarith))
    have hQ2 : ‖aeval ω (Q (N + 1))‖ < Real.exp (-(α * Bil)) :=
      (hQb (N + 1)).trans_lt (Real.exp_lt_exp.mpr (by unfold polyWeight; linarith))
    have := lt_of_le_of_lt hlow (max_lt hQ1 hQ2)
    exact lt_irrefl _ this
  -- hence `‖Q N (ω)‖` is constant
  have hconst : ∀ N, ‖aeval ω (Q N)‖ = ‖aeval ω (Q 0)‖ := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [← ih]
      exact (norm_aeval_eq_of_primitive_irreducible_not_isCoprime' (hQp N) (hQp (N + 1))
        (hQi N) (hQi (N + 1)) (hnotcop N) ω).symm
  -- and bounded by `exp(-(K/2) τ_N) → 0`
  have hbound : ∀ N, ‖aeval ω (Q 0)‖ ≤ Real.exp (-(K / 2 * τ N)) := by
    intro N
    rw [← hconst N]
    refine (hQb N).trans (Real.exp_le_exp.mpr ?_)
    unfold polyWeight
    have hm1 : (1 : ℝ) ≤ ((Q N).natDegree : ℝ) := by exact_mod_cast hQd N
    have := polySizeInt_nonneg_of_ne_zero (hQ0 N)
    have := hδ_pos N
    have := hτ_pos N
    have h1 : K / 2 * τ N * 1 ≤ K / 2 * τ N * ((Q N).natDegree : ℝ) :=
      mul_le_mul_of_nonneg_left hm1 (by positivity)
    have h2 : 0 ≤ K / 2 * δ N * polySizeInt (Q N) := by positivity
    linarith
  have hzero : aeval ω (Q 0) = 0 := by
    by_contra hne
    have hpos : 0 < ‖aeval ω (Q 0)‖ := norm_pos_iff.mpr hne
    have htend : Tendsto (fun N => Real.exp (-(K / 2 * τ N))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop (by positivity) hτ_top)
    obtain ⟨N, hN⟩ := ((tendsto_order.1 htend).2 _ hpos).exists
    linarith [hbound N]
  exact ⟨⟨Q 0, hQp 0, hQi 0, hzero⟩, isAlgebraic_of_aeval_int_eq_zero (hQ0 0) hzero⟩

/-- Eventual form of `gelfond_criterion_asymmetric`: hypotheses only for `N ≥ N₀`. -/
theorem gelfond_criterion_asymmetric_eventually {ω : ℂ} {P : ℕ → ℤ[X]} {δ τ : ℕ → ℝ}
    {C K : ℝ} {N₀ : ℕ}
    (hC : 1 ≤ C) (hK : 2 * gelfondConst ω * C < K)
    (hδ_pos : ∀ N ≥ N₀, 0 < δ N) (hτ_pos : ∀ N ≥ N₀, 0 < τ N)
    (hδ_mono : ∀ N ≥ N₀, δ N ≤ δ (N + 1)) (hτ_mono : ∀ N ≥ N₀, τ N ≤ τ (N + 1))
    (hδ_step : ∀ N ≥ N₀, δ (N + 1) ≤ C * δ N) (hτ_step : ∀ N ≥ N₀, τ (N + 1) ≤ C * τ N)
    (hτ_top : Tendsto τ atTop atTop)
    (hP_ne : ∀ N ≥ N₀, P N ≠ 0)
    (hP_deg : ∀ N ≥ N₀, ((P N).natDegree : ℝ) ≤ δ N)
    (hP_size : ∀ N ≥ N₀, polySizeInt (P N) ≤ τ N)
    (hP_eval : ∀ N ≥ N₀, ‖aeval ω (P N)‖ ≤ Real.exp (-K * δ N * τ N)) :
    (∃ Q : ℤ[X], Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ aeval ω Q = 0) ∧
      IsAlgebraic ℚ ω := by
  refine gelfond_criterion_asymmetric (P := fun k => P (N₀ + k)) (δ := fun k => δ (N₀ + k))
    (τ := fun k => τ (N₀ + k)) hC hK (fun k => hδ_pos _ (by omega)) (fun k => hτ_pos _ (by omega))
    (monotone_nat_of_le_succ fun k => by simpa [Nat.add_assoc] using hδ_mono (N₀ + k) (by omega))
    (monotone_nat_of_le_succ fun k => by simpa [Nat.add_assoc] using hτ_mono (N₀ + k) (by omega))
    (fun k => by simpa [Nat.add_assoc] using hδ_step (N₀ + k) (by omega))
    (fun k => by simpa [Nat.add_assoc] using hτ_step (N₀ + k) (by omega))
    (hτ_top.comp (by simpa [add_comm] using Filter.tendsto_add_atTop_nat N₀))
    (fun k => hP_ne _ (by omega)) (fun k => hP_deg _ (by omega)) (fun k => hP_size _ (by omega))
    (fun k => hP_eval _ (by omega))

/-- Symmetric specialisation `δ = τ = σ`: Mahler-size Gel'fond with threshold `K > 2 α C`. -/
theorem gelfond_criterion_symmetric_of_asymmetric {ω : ℂ} {P : ℕ → ℤ[X]} {σ : ℕ → ℝ} {C K : ℝ}
    (hC : 1 ≤ C) (hK : 2 * gelfondConst ω * C < K) (hσ_pos : ∀ N, 0 < σ N)
    (hσ_mono : Monotone σ) (hσ_step : ∀ N, σ (N + 1) ≤ C * σ N)
    (hσ_top : Tendsto σ atTop atTop) (hP_ne : ∀ N, P N ≠ 0)
    (hP_size : ∀ N, polySizeInt (P N) ≤ σ N)
    (hP_eval : ∀ N, ‖aeval ω (P N)‖ ≤ Real.exp (-K * σ N ^ 2)) :
    (∃ Q : ℤ[X], Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ aeval ω Q = 0) ∧
      IsAlgebraic ℚ ω :=
  gelfond_criterion_asymmetric hC hK hσ_pos hσ_pos hσ_mono hσ_mono hσ_step hσ_step hσ_top hP_ne
    (fun N => (natDegree_le_polySizeInt_of_ne_zero (hP_ne N)).trans (hP_size N)) hP_size
    (fun N => by rw [mul_assoc, ← sq]; exact hP_eval N)

/-- The `(δ_N, τ_N) = (N + 1, (N + 1)^2)` instance: cubic approximation exponent. -/
theorem gelfond_criterion_linear_degree_quadratic_size {ω : ℂ} {P : ℕ → ℤ[X]} {K : ℝ}
    (hK : 8 * gelfondConst ω < K) (hP_ne : ∀ N, P N ≠ 0)
    (hP_deg : ∀ N, (P N).natDegree ≤ N + 1)
    (hP_size : ∀ N, polySizeInt (P N) ≤ ((N : ℝ) + 1) ^ 2)
    (hP_eval : ∀ N, ‖aeval ω (P N)‖ ≤ Real.exp (-K * ((N : ℝ) + 1) ^ 3)) :
    (∃ Q : ℤ[X], Q.IsPrimitive ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ aeval ω Q = 0) ∧
      IsAlgebraic ℚ ω := by
  refine gelfond_criterion_asymmetric (δ := fun N => (N : ℝ) + 1)
    (τ := fun N => ((N : ℝ) + 1) ^ 2) (C := 4) (by norm_num) (by linarith)
    (fun N => by positivity) (fun N => by positivity) ?_ ?_ ?_ ?_ ?_ hP_ne ?_ hP_size ?_
  · intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    simp only
    linarith
  · intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    simp only
    nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  · intro N
    push_cast
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · intro N
    push_cast
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp h1
  · intro N
    have := hP_deg N
    exact_mod_cast this
  · intro N
    have h : -K * ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 = -K * ((N : ℝ) + 1) ^ 3 := by ring
    rw [h]
    exact hP_eval N

/-- In the `(N + 1, (N + 1)^2)` regime the asymmetric threshold `exp(-K (N+1)^3)` is eventually
strictly larger than the symmetric threshold `exp(-K' σ_N^2)` with `σ_N = (N + 1)^2`. -/
theorem asymmetric_threshold_eventually_weaker {K K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (-K' * (((N : ℝ) + 1) ^ 2) ^ 2) < Real.exp (-K * ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ 2) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (K / K')
  filter_upwards [Filter.eventually_ge_atTop M] with N hN
  rw [Real.exp_lt_exp]
  have hN' : (M : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < ((N : ℝ) + 1) ^ 3 := by positivity
  have hKlt : K < K' * ((N : ℝ) + 1) := by
    rw [div_lt_iff₀ hK'] at hM
    nlinarith
  have : K * ((N : ℝ) + 1) ^ 3 < K' * ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ 3 :=
    mul_lt_mul_of_pos_right hKlt hpos
  nlinarith

/-- `0 ≤ liouvilleNumber 2 ≤ 2`. -/
theorem liouvilleNumber_two_mem_Icc : 0 ≤ liouvilleNumber 2 ∧ liouvilleNumber 2 ≤ 2 := by
  have hm : (1 : ℝ) < 2 := by norm_num
  have hsplit := LiouvilleNumber.partialSum_add_remainder hm 0
  have hps : LiouvilleNumber.partialSum 2 0 = 1 / 2 := by
    simp [LiouvilleNumber.partialSum]
  have hrem_pos : 0 < LiouvilleNumber.remainder 2 0 := LiouvilleNumber.remainder_pos hm 0
  have hrem_lt : LiouvilleNumber.remainder 2 0 < 1 := by
    have h := LiouvilleNumber.remainder_lt' 0 hm
    norm_num [Nat.factorial] at h
    exact h
  constructor <;> linarith

/-- **O3 (the constant threshold on `K` cannot be dropped).** With `K = 1/10`, `δ_N = N + 2`,
`τ_N = 2 (N + 2)^2`, every other hypothesis of `gelfond_criterion_asymmetric` holds for the
transcendental `ω = liouvilleNumber 2` (Dirichlet/Siegel pigeonhole polynomials). -/
theorem o3_asymmetric_threshold_constant_necessary :
    ∃ (ω : ℂ) (P : ℕ → ℤ[X]) (δ τ : ℕ → ℝ),
      (∀ N, 0 < δ N) ∧ (∀ N, 0 < τ N) ∧ Monotone δ ∧ Monotone τ ∧
      (∀ N, δ (N + 1) ≤ 4 * δ N) ∧ (∀ N, τ (N + 1) ≤ 4 * τ N) ∧ Tendsto τ atTop atTop ∧
      (∀ N, P N ≠ 0) ∧ (∀ N, ((P N).natDegree : ℝ) ≤ δ N) ∧
      (∀ N, polySizeInt (P N) ≤ τ N) ∧
      (∀ N, ‖aeval ω (P N)‖ ≤ Real.exp (-(1 / 10) * δ N * τ N)) ∧
      ¬ IsAlgebraic ℚ ω := by
  set x : ℝ := liouvilleNumber 2
  have hx_trans : Transcendental ℤ x := transcendental_liouvilleNumber (by norm_num)
  have hx_not_alg : ¬ IsAlgebraic ℚ (x : ℂ) :=
    not_isAlgebraic_rat_complex_of_transcendental_int hx_trans
  obtain ⟨hx0, hx2⟩ := liouvilleNumber_two_mem_Icc
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hP : ∀ N : ℕ, ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ N + 2 ∧
      polySupNormInt Q ≤ ((2 ^ ((N + 2) * (N + 2)) : ℕ) : ℝ) ∧
      ‖aeval (x : ℂ) Q‖ ≤ (((N + 2 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (N + 2) /
        (((2 ^ ((N + 2) * (N + 2)) : ℕ) : ℝ)) ^ (N + 2) := fun N =>
    exists_nonzero_int_poly_pigeonhole hx0 hx2 (by omega) (Nat.one_le_two_pow)
  choose P hP0 hPdeg hPsup hPev using hP
  refine ⟨(x : ℂ), P, fun N => (N : ℝ) + 2, fun N => 2 * ((N : ℝ) + 2) ^ 2,
    fun N => by positivity, fun N => by positivity, ?_, ?_, ?_, ?_, ?_, hP0, ?_, ?_, ?_,
    hx_not_alg⟩
  · intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  · intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  · intro N
    push_cast
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · intro N
    push_cast
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp h1).const_mul_atTop
      (by norm_num)
  · intro N
    have := hPdeg N
    have h : ((P N).natDegree : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h
    exact h
  · intro N
    set d : ℝ := (N : ℝ) + 2 with hd
    have hd2 : (2 : ℝ) ≤ d := by simp only [hd]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have h32 := polySizeInt_le_three_halves_polyNaiveSizeInt (hP0 N)
    have hsup1 := one_le_polySupNormInt_of_ne_zero (hP0 N)
    have hlogsup : Real.log (polySupNormInt (P N)) ≤ d * d * Real.log 2 := by
      refine (Real.log_le_log (by linarith) (hPsup N)).trans (le_of_eq ?_)
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have hdeg : ((P N).natDegree : ℝ) ≤ d := by
      have h : ((P N).natDegree : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast hPdeg N
      push_cast at h
      exact h
    unfold polyNaiveSizeInt at h32
    show polySizeInt (P N) ≤ 2 * d ^ 2
    nlinarith
  · intro N
    set d : ℝ := (N : ℝ) + 2 with hd
    have hd2 : (2 : ℝ) ≤ d := by simp only [hd]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    refine (hPev N).trans ?_
    have hcast : (((N + 2 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (N + 2) /
        (((2 ^ ((N + 2) * (N + 2)) : ℕ) : ℝ)) ^ (N + 2) =
        Real.exp (Real.log (d + 1) + d * Real.log 2 - d * d * d * Real.log 2) := by
      have h2 : ∀ k : ℕ, (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := fun k => by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_log two_pos]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, h2, h2, sub_eq_add_neg, Real.exp_add,
        Real.exp_add, Real.exp_log (by positivity), Real.exp_neg, div_eq_mul_inv]
      push_cast
      rw [hd]
    rw [hcast, Real.exp_le_exp]
    have hlog : Real.log (d + 1) ≤ d := by
      have := Real.add_one_le_exp d
      have h := Real.log_le_log (by positivity) this
      rwa [Real.log_exp] at h
    show Real.log (d + 1) + d * Real.log 2 - d * d * d * Real.log 2 ≤ -(1 / 10) * d * (2 * d ^ 2)
    have hd3 : 4 * d ≤ d * d * d := by nlinarith
    nlinarith


/-! ## Part II: Lindemann–Weierstrass and low-dimensional Schanuel on the barrier models -/

section BarrierLW

open PiTower.FrozenRound4

/-- Abstract Lindemann–Weierstrass property of `(F, E)` over `ℚ`. -/
def SatisfiesLW (F : Type) [Field F] [CharZero F] (E : F → Fˣ) : Prop :=
  ∀ {n : ℕ} (a : Fin n → F), LinearIndependent ℚ a → (∀ i : Fin n, IsAlgebraic ℚ (a i)) →
    AlgebraicIndependent ℚ (fun i => ((E (a i) : Fˣ) : F))

/-- Abstract Lindemann–Weierstrass property of `(F, E)` over `ℚ̄ = algebraicClosure ℚ F`. -/
def SatisfiesLWOverQBar (F : Type) [Field F] [CharZero F] (E : F → Fˣ) : Prop :=
  ∀ {n : ℕ} (a : Fin n → F), LinearIndependent ℚ a → (∀ i : Fin n, IsAlgebraic ℚ (a i)) →
    AlgebraicIndependent ↥(algebraicClosure ℚ F) (fun i => ((E (a i) : Fˣ) : F))

variable {K : Type} [Field K] [CharZero K]

/-- The `ℚ`-span of algebraic elements lies in `algebraicClosure ℚ K`. -/
theorem mem_algebraicClosure_of_mem_span {S : Set K}
    (hS : ∀ s ∈ S, IsAlgebraic ℚ s) {v : K} (hv : v ∈ Submodule.span ℚ S) :
    v ∈ algebraicClosure ℚ K := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact mem_algebraicClosure_iff.2 (hS x hx)
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul q x _ hx =>
    rw [Rat.smul_def]
    exact mul_mem (SubfieldClass.ratCast_mem _ q) hx

/-- **Dual anchor lemma.** If `E` is a homomorphism, some `d₁ ∈ D₀` is transcendental over `ℚ`,
and `δ_{ℚ̄}(V) ≥ 0` for every finite-dimensional `V` with `¬ D₀ ≤ V`, then `(K, E)` satisfies
Lindemann–Weierstrass over `ℚ̄`. -/
theorem satisfiesLWOverQBar_of_predim_avoiding_subspace (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (D₀ : Submodule ℚ K)
    (hanchor : ∃ d₁ ∈ D₀, Transcendental ℚ d₁)
    (hpredim : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) :
    SatisfiesLWOverQBar K E := by
  intro n a hli halg
  set V : Submodule ℚ K := Submodule.span ℚ (Set.range a) with hVdef
  have hVQ : ∀ v ∈ V, v ∈ algebraicClosure ℚ K := fun v hv =>
    mem_algebraicClosure_of_mem_span (by rintro _ ⟨i, rfl⟩; exact halg i) hv
  have hnot : ¬ D₀ ≤ V := by
    rintro hle
    obtain ⟨d₁, hd, htr⟩ := hanchor
    exact htr (mem_algebraicClosure_iff.1 (hVQ d₁ (hle hd)))
  have hfin : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range a)
  have hP := hpredim V hfin hnot
  unfold ZilberPredimNonnegOverQBar at hP
  have hrank : Module.rank ℚ V = n := by
    rw [hVdef, rank_span hli, Cardinal.mk_range_eq _ hli.injective, Cardinal.mk_fin]
  rw [hrank] at hP
  set Qb := algebraicClosure ℚ K
  set S : Set K := expGraphSet (D := ⊤) (fun x => E x.1) V le_top with hSdef
  set M := IntermediateField.adjoin (E := K) ↥Qb S
  have hEmem : ∀ v ∈ V, ((E v : Kˣ) : K) ∈ M := fun v hv =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨v, hv⟩, rfl⟩)
  have hVmem : ∀ v ∈ V, v ∈ M := fun v hv => IntermediateField.subset_adjoin _ _ (Or.inl hv)
  let xM : Fin n → M := fun i => ⟨E (a i), hEmem (a i) (Submodule.subset_span ⟨i, rfl⟩)⟩
  set L' : IntermediateField ↥Qb M := IntermediateField.adjoin ↥Qb (Set.range xM)
  -- every element of `M` is algebraic over `L' = ℚ̄(E ∘ a)`
  have hL'alg : ∀ z : M, z ∈ L' → IsAlgebraic L' z := fun z hz => by
    have : z = algebraMap L' M ⟨z, hz⟩ := rfl
    rw [this]
    exact isAlgebraic_algebraMap _
  have hEV : ∀ v (hv : v ∈ V), IsAlgebraic L' (⟨E v, hEmem v hv⟩ : M) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hL'alg _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    | zero =>
      have : (⟨E 0, hEmem 0 (zero_mem V)⟩ : M) = 1 := Subtype.ext (by simp [h0])
      rw [this]
      exact isAlgebraic_one
    | add x y hx hy ihx ihy =>
      have : (⟨E (x + y), hEmem _ (add_mem hx hy)⟩ : M) =
          (⟨E x, hEmem x hx⟩ : M) * ⟨E y, hEmem y hy⟩ := Subtype.ext (by simp [hadd])
      rw [this]
      exact ihx.mul ihy
    | smul q x hx ihx =>
      have hden : ((q.den : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      have hkey : (q.den : ℕ) • (q • x) = (q.num : ℤ) • x := by
        rw [nsmul_eq_mul, zsmul_eq_mul, Rat.smul_def, ← mul_assoc, Rat.cast_def,
          mul_div_cancel₀ _ hden]
      have hpow : (⟨E (q • x), hEmem _ (V.smul_mem q hx)⟩ : M) ^ q.den =
          (⟨E x, hEmem x hx⟩ : M) ^ q.num := by
        apply Subtype.ext
        have hz : (((⟨E x, hEmem x hx⟩ : M) ^ q.num : M) : K) = ((E x : Kˣ) : K) ^ q.num :=
          map_zpow₀ M.val _ _
        rw [SubmonoidClass.coe_pow, hz]
        rw [← Units.val_pow_eq_pow_val, ← PiTower.BarrierModelsSatisfyAil.E_nsmul h0 hadd, hkey,
          PiTower.BarrierModelsSatisfyAil.E_zsmul h0 hadd, Units.val_zpow_eq_zpow_val]
      refine IsAlgebraic.of_pow q.pos ?_
      rw [hpow, ← mem_algebraicClosure_iff] at *
      exact zpow_mem ihx _
  let fL : S → M := fun s => ⟨s.1, IntermediateField.subset_adjoin _ _ s.2⟩
  have htop : (IntermediateField.adjoin ↥Qb (Set.range fL) : IntermediateField ↥Qb M) = ⊤ := by
    ext ⟨y, hy⟩
    simp only [IntermediateField.mem_top, iff_true]
    have hsub : M ≤ (IntermediateField.adjoin ↥Qb (Set.range fL)).map M.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      exact ⟨fL ⟨z, hz⟩, IntermediateField.subset_adjoin _ _ ⟨⟨z, hz⟩, rfl⟩, rfl⟩
    obtain ⟨⟨z, hz⟩, hz_mem, hzy⟩ := hsub hy
    have hEq : (⟨z, hz⟩ : M) = ⟨y, hy⟩ := Subtype.ext hzy
    rwa [← hEq]
  have hall : Algebra.IsAlgebraic L' M := by
    constructor
    intro z
    have hz : z ∈ IntermediateField.adjoin ↥Qb (Set.range fL) := by rw [htop]; trivial
    have hle : IntermediateField.adjoin ↥Qb (Set.range fL) ≤
        (algebraicClosure L' M).restrictScalars ↥Qb := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨s, hs | ⟨⟨v, hv⟩, rfl⟩⟩, rfl⟩
      · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
        refine hL'alg _ ?_
        have : fL ⟨s, Or.inl hs⟩ = algebraMap ↥Qb M ⟨s, hVQ s hs⟩ := rfl
        rw [this]
        exact IntermediateField.algebraMap_mem _ _
      · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
        exact hEV v hv
    exact mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars _).1 (hle hz))
  have : Algebra.IsAlgebraic (Algebra.adjoin ↥Qb (Set.range xM)) M :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 hall
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ↥Qb xM
    (by rw [Cardinal.mk_fin]; exact hP)
  exact hb.1.map' (f := M.val) Subtype.val_injective

/-- LW over `ℚ̄` implies LW over `ℚ`. -/
theorem satisfiesLW_of_satisfiesLWOverQBar {E : K → Kˣ} (h : SatisfiesLWOverQBar K E) :
    SatisfiesLW K E := fun a hli halg =>
  (h a hli halg).restrictScalars (algebraMap ℚ ↥(algebraicClosure ℚ K)).injective

/-- **Dual anchor lemma, `ℚ` form.** Same hypotheses as
`satisfiesLWOverQBar_of_predim_avoiding_subspace`; conclusion `SatisfiesLW K E`. -/
theorem satisfiesLW_of_predim_avoiding_subspace (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (D₀ : Submodule ℚ K)
    (hanchor : ∃ d₁ ∈ D₀, Transcendental ℚ d₁)
    (hpredim : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) :
    SatisfiesLW K E :=
  satisfiesLW_of_satisfiesLWOverQBar
    (satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd D₀ hanchor hpredim)

/-- Zilber's subspace form of Schanuel's property up to dimension `k`:
`δ_{ℚ̄}(V) ≥ 0` for every `ℚ`-subspace `V` with `dim V ≤ k`. -/
def SatisfiesSchanuelPredimUpTo (F : Type) [Field F] [CharZero F] (E : F → Fˣ) (k : ℕ) : Prop :=
  ∀ V : Submodule ℚ F, FiniteDimensional ℚ V → Module.finrank ℚ V ≤ k →
    ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top

/-- If `δ_{ℚ̄}(V) ≥ 0` whenever `¬ D₀ ≤ V`, then it holds for every `V` with
`dim V < dim D₀` (dimension alone forces `¬ D₀ ≤ V`). -/
theorem satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace (E : K → Kˣ)
    (D₀ : Submodule ℚ K) [FiniteDimensional ℚ D₀] {k : ℕ} (hk : k < Module.finrank ℚ D₀)
    (hpredim : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) :
    SatisfiesSchanuelPredimUpTo K E k := by
  intro V hV hVk
  refine hpredim V hV fun hle => ?_
  have := Submodule.finrank_mono hle
  omega

/-- A submodule spanned by `m` independent vectors has `finrank` equal to `m`. -/
theorem finrank_span_eq_of_linearIndependent_subtype {D : Submodule ℚ K} {m : ℕ}
    {y : Fin m → D} (hli : LinearIndependent ℚ y)
    (hD : D = Submodule.span ℚ (Set.range fun j : Fin m => (y j : K))) :
    Module.finrank ℚ D = m := by
  have hli' : LinearIndependent ℚ (fun j : Fin m => (y j : K)) := hli.map' D.subtype D.ker_subtype
  have h := finrank_span_eq_card hli'
  rw [Fintype.card_fin] at h
  rw [← h]
  exact (LinearEquiv.ofEq _ _ hD).finrank_eq

/-- A non-zero algebraic multiple of a transcendental element is transcendental. -/
theorem transcendental_mul_of_isAlgebraic {a b : K} (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0)
    (hb : Transcendental ℚ b) : Transcendental ℚ (a * b) := by
  intro hab
  apply hb
  have hb_eq : b = a⁻¹ * (a * b) := by field_simp
  rw [hb_eq, ← mem_algebraicClosure_iff]
  exact mul_mem (inv_mem (mem_algebraicClosure_iff.2 ha)) (mem_algebraicClosure_iff.2 hab)

open PiTower.BarrierModelsSatisfyAil in
/-- **T4.2 barrier: LW and 4-dimensional Schanuel over `ℚ̄`, sharp at dimension 5.**
For every `N ≥ 2` the barrier model with `^4 π_K = N` satisfies LW over `ℚ̄` and `ℚ`, the full
AIL suite, and `δ(V) ≥ 0` for every `V` with `dim V ≤ 4`, while `δ(D₀) < 0` with `dim D₀ = 5`. -/
theorem t4_2_barrier_lw_and_schanuel_four : ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K) (D₀ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      D₀ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      Module.finrank ℚ D₀ = 5 ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧
      SatisfiesAIL K E ∧ SatisfiesHermiteLindemann K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesSchanuelPredimUpTo K E 4 ∧
      ¬ ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) D₀ le_top := by
  intro N hN
  obtain ⟨K, _, _, _, _, E, i_K, π_K, ℓ, w₂, w₃, D₀, y, h0, hadd, hsurj, hy0, hy1, hy2, hy3,
    hy4, hE0, hE1, hE2, hE3, hE4, hi, hπ, hli, hspan, hker, hpred⟩ :=
    PiTower.FrozenRound3.frozen_T4_2 N hN
  have hpred' : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top :=
    fun V hV hle => (zilberPredim_round3_iff_round4 _ V le_top).1 (hpred V hV hle)
  have hrank : Module.finrank ℚ D₀ = 5 := finrank_span_eq_of_linearIndependent_subtype hli hspan
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  -- anchor: `i_K * π_K ∈ D₀` is transcendental (`i_K` is algebraic and non-zero)
  have hi0 : i_K ≠ 0 := by
    rintro rfl
    norm_num at hi
  have hialg : IsAlgebraic ℚ i_K := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [hi]
    exact isAlgebraic_one.neg
  have hanchor : ∃ d₁ ∈ D₀, Transcendental ℚ d₁ :=
    ⟨y 0, (y 0).2, by rw [hy0]; exact transcendental_mul_of_isAlgebraic hialg hi0 hπ⟩
  have hLWQ : SatisfiesLWOverQBar K E := satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd D₀ hanchor hpred'
  have hAIL : SatisfiesAIL K E := by
    refine satisfiesAIL_of_predim_avoiding_subspace E h0 hadd D₀ ⟨y 1, (y 1).2, ?_⟩ hpred'
    rw [hE1]
    exact hπ
  have hSC := satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E D₀
    (by omega : 4 < Module.finrank ℚ D₀) hpred'
  have hneg : ¬ ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) D₀ le_top := by
    have h := PiTower.ExponentialFieldBarrier.w_t4_2_proper_subspace N K D₀ (fun d => E d.1)
      (by simpa using h0) (fun a b => hadd a b) i_K π_K ℓ w₂ w₃ y hy0 hy1 hy2 hy3 hy4
      hE0 hE1 hE2 hE3 hE4 hi hli hspan
    exact h
  have hrange : Set.range (fun j : Fin 5 => (y j : K)) =
      Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ] := by
    congr 1
    funext j
    fin_cases j <;> simp [hy0, hy1, hy2, hy3, hy4]
  rw [hy0] at hE0
  rw [hy1] at hE1
  rw [hy2] at hE2
  rw [hy3] at hE3
  rw [hy4] at hE4
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, i_K, π_K, ℓ, w₂, w₃,
    D₀, h0, hadd, hsurj, hi, hπ, hE0, hE1, hE2, hE3, hE4, hker, hspan.trans (by rw [hrange]),
    hrank, hLWQ, satisfiesLW_of_satisfiesLWOverQBar hLWQ, h1, h2, h3, h4, h5, h6, h7, hSC, hneg⟩

open PiTower.BarrierModelsSatisfyAil in
/-- **R4.1b barrier: LW and 2-dimensional Schanuel over `ℚ̄`.** For every non-integer rational
`r > 1` and `N ≥ 2` the barrier model with `^4_λ r = N` satisfies LW over `ℚ̄` and `ℚ`, the full
AIL suite, and `δ(V) ≥ 0` for every `V` with `dim V ≤ 2` (`dim T_r = 3`). -/
theorem r4_1b_barrier_lw_and_schanuel_two :
    ∀ r : ℚ, 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K) (T_r : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      T_r = Submodule.span ℚ (Set.range ![lam, β * lam, γ * lam]) ∧
      Module.finrank ℚ T_r = 3 ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧
      SatisfiesAIL K E ∧ SatisfiesHermiteLindemann K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesSchanuelPredimUpTo K E 2 := by
  intro r hr hnint N hN
  obtain ⟨K, _, _, _, _, E, τ, lam, β, γ, T_r, t, h0, hadd, hsurj, hτ, hβ, hβirr, hγ, ht0, ht1,
    ht2, hE1, hE2, hE3, hE4, hli, hspan, hker, hpred⟩ :=
    PiTower.FrozenRound4.frozen_R4_1b r hr hnint N hN
  have hrank : Module.finrank ℚ T_r = 3 := finrank_span_eq_of_linearIndependent_subtype hli hspan
  have : FiniteDimensional ℚ T_r := Module.finite_of_finrank_pos (by omega)
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [h0, Units.val_one] at hE1
    have : r = 1 := by exact_mod_cast hE1.symm
    linarith
  have hanchor : ∃ d₁ ∈ T_r, Transcendental ℚ d₁ := by
    by_cases hlam : IsAlgebraic ℚ lam
    · refine ⟨t 2, (t 2).2, ?_⟩
      rw [ht2, mul_comm]
      exact transcendental_mul_of_isAlgebraic hlam hlam0 hγ
    · exact ⟨t 0, (t 0).2, by rw [ht0]; exact hlam⟩
  have hLWQ : SatisfiesLWOverQBar K E := satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd T_r hanchor hpred
  have hAIL : SatisfiesAIL K E := by
    refine satisfiesAIL_of_predim_avoiding_subspace E h0 hadd T_r ⟨t 1, (t 1).2, ?_⟩ hpred
    rw [ht1, hE3]
    exact hγ
  have hSC := satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E T_r
    (by omega : 2 < Module.finrank ℚ T_r) hpred
  have hrange : Set.range (fun j : Fin 3 => (t j : K)) = Set.range ![lam, β * lam, γ * lam] := by
    congr 1
    funext j
    fin_cases j <;> simp [ht0, ht1, ht2]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, τ, lam, β, γ, T_r,
    h0, hadd, hsurj, hτ, hβ, hβirr, hγ, hE1, hE2, hE3, hE4, hker, hspan.trans (by rw [hrange]),
    hrank, hLWQ, satisfiesLW_of_satisfiesLWOverQBar hLWQ, h1, h2, h3, h4, h5, h6, h7, hSC⟩


/-- O3: the transcendental anchor cannot be dropped from
`satisfiesLWOverQBar_of_predim_avoiding_subspace`. On `(ℚ, E = 1)` with `D₀ = ⊤` the predimension
hypothesis holds (the only `V` with `¬ ⊤ ≤ V` is `⊥`, and one exists), `D₀` has no
transcendental element, and LW fails at `![1]`. -/
theorem o3_lw_transcendental_anchor_necessary :
    ∃ (E : ℚ → ℚˣ) (D₀ : Submodule ℚ ℚ),
      E 0 = 1 ∧ (∀ a b : ℚ, E (a + b) = E a * E b) ∧
      (¬ ∃ d₁ ∈ D₀, Transcendental ℚ d₁) ∧
      (∃ V : Submodule ℚ ℚ, FiniteDimensional ℚ V ∧ ¬ D₀ ≤ V) ∧
      (∀ V : Submodule ℚ ℚ, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
        ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) ∧
      ¬ SatisfiesLW ℚ E := by
  refine ⟨fun _ => 1, ⊤, rfl, fun _ _ => (mul_one 1).symm, ?_, ?_, ?_, ?_⟩
  · rintro ⟨d₁, _, htr⟩
    exact htr (isAlgebraic_algebraMap d₁)
  · refine ⟨⊥, inferInstance, ?_⟩
    intro hle
    have h1 : (1 : ℚ) ∈ (⊥ : Submodule ℚ ℚ) := hle Submodule.mem_top
    simp at h1
  · intro V _ hV
    have hVbot : V = ⊥ := by
      by_contra hne
      obtain ⟨v, hvV, hv0⟩ := (Submodule.ne_bot_iff V).1 hne
      apply hV
      intro z _
      have hz : z = (z / v) • v := by rw [smul_eq_mul, div_mul_cancel₀ _ hv0]
      rw [hz]
      exact V.smul_mem _ hvV
    subst hVbot
    show Module.rank ℚ ↥(⊥ : Submodule ℚ ℚ) ≤ _
    rw [rank_bot]
    exact zero_le
  · intro h
    have hli : LinearIndependent ℚ ![(1 : ℚ)] :=
      linearIndependent_unique_iff.2 (by simp)
    have hai := h ![(1 : ℚ)] hli (fun _ => by simpa using isAlgebraic_one)
    exact hai.transcendental 0 (by simpa using isAlgebraic_one)

end BarrierLW

end PiTower.AsymmetricGelfondAndBarrierLw
