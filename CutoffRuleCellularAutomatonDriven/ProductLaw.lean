/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Limit
public import CutoffRuleCellularAutomatonDriven.Comparison
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounds for a product density, and the normalized function on the letters

Let `q` be a law on the two bits and `φ` a function on them with mean `0` and second moment `1`. The distance `densityDist` of
the density `Π (1 + β_i φ(W_i))` from `1` is close to `normalDist (Σ β_i ^ 2)` if all `|β_i|` are small and `Σ β_i ^ 2` stays
below a fixed bound. It is close to `1` if `Σ β_i ^ 2` is large and the density has no negative factor. The last part
treats the function `φ = letterSign a b` for the law `ϖ` of one letter, for rates `a, b < 1`.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

/-! ## Two bounds for a product density -/

/-- Lemma 5 when the sum of squares stays bounded. -/
theorem densityDist_small (q φ : Bool → ℝ) (hq : ∀ w, 0 ≤ q w) (h1 : ∑ w, q w = 1) (h0 : ∑ w, q w * φ w = 0)
    (h2 : ∑ w, q w * φ w ^ 2 = 1) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (m : ℕ) (β : Fin m → ℝ), (∀ i, |β i| ≤ δ) → ∑ i, β i ^ 2 ≤ s →
      |densityDist q φ β - normalDist (∑ i, β i ^ 2)| ≤ ε := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => by positivity
  choose M β hβ hs hbad using fun k : ℕ => hcon (1 / (k + 1)) (hpos k)
  have hmem : ∀ k, ∑ i, β k i ^ 2 ∈ Set.Icc 0 s := fun k => ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, hs k⟩
  obtain ⟨S, -, g, hg, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hδ : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 := tendsto_densityDist q φ hq h1 h0 h2 (fun k => M (g k)) (fun k => β (g k)) (fun k => 1 / ((g k : ℕ) + 1))
    (hδ.comp hg.tendsto_atTop) (fun k => hβ (g k)) hlim
  have h4 := (h3.sub ((normalDist_continuous.tendsto S).comp hlim)).abs
  rw [sub_self, abs_zero] at h4
  obtain ⟨k, hk⟩ := (h4.eventually_lt_const hε).exists
  exact absurd hk (not_lt.2 (hbad (g k)).le)

theorem densityDist_le_one (q φ : Bool → ℝ) (hq : ∀ w, 0 ≤ q w) (h1 : ∑ w, q w = 1) {m : ℕ} (β : Fin m → ℝ)
    (hβ : ∀ i w, 0 ≤ 1 + β i * φ w) : densityDist q φ β ≤ 1 := by
  have e : ∑ W : Fin m → Bool, ∏ i, q (W i) = 1 := by
    rw [sum_words fun _ w => q w]
    simp only [h1, Finset.prod_const_one]
  rw [← e]
  refine Finset.sum_le_sum fun W _ => max_le ?_ (Finset.prod_nonneg fun i _ => hq _)
  have : 0 ≤ ∏ i, (q (W i) * (1 + β i * φ (W i))) := Finset.prod_nonneg fun i _ => mul_nonneg (hq _) (hβ i _)
  linarith

/-- Lemma 5 when the sum of squares is large. -/
theorem densityDist_large (q φ : Bool → ℝ) (hq : ∀ w, 0 ≤ q w) (h1 : ∑ w, q w = 1) (h0 : ∑ w, q w * φ w = 0)
    (h2 : ∑ w, q w * φ w ^ 2 = 1) {B : ℝ} (hB : ∀ w, φ w ^ 2 ≤ B) {m : ℕ} (β : Fin m → ℝ)
    (hβ : ∀ i w, 0 ≤ 1 + β i * φ w) (hS : 0 < ∑ i, β i ^ 2) :
    1 - 4 * (1 + B) / ∑ i, β i ^ 2 ≤ densityDist q φ β := by
  classical
  set S := ∑ i, β i ^ 2 with hSdef
  let A : (Fin m → Bool) → Prop := fun W => S / 2 ≤ ∑ i, β i * φ (W i)
  rw [Fintype.sum_bool] at h0 h1 h2
  have hq1 : ∑ W, (if A W then ∏ i, q (W i) else 0) ≤ S / (S / 2) ^ 2 := by
    refine product_chebyshev (fun _ => q) (fun i w => β i * φ w) (fun _ => hq) (fun _ => by rw [Fintype.sum_bool, h1])
      (fun i => ?_) (le_of_eq ?_) (by positivity) A fun W hW => pow_le_pow_left₀ (by positivity) hW 2
    · rw [Fintype.sum_bool]
      linear_combination β i * h0
    · rw [hSdef]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      linear_combination β i ^ 2 * h2
  have hq2 : ∑ W, (if ¬ A W then ∏ i, (q (W i) * (1 + β i * φ (W i))) else 0) ≤ B * S / (S / 2) ^ 2 := by
    refine product_chebyshev (fun i w => q w * (1 + β i * φ w)) (fun i w => β i * φ w - β i ^ 2)
      (fun i w => mul_nonneg (hq w) (hβ i w)) (fun i => ?_) (fun i => ?_) ?_ (by positivity) (fun W => ¬ A W)
      fun W hW => ?_
    · rw [Fintype.sum_bool]
      linear_combination h1 + β i * h0
    · rw [Fintype.sum_bool]
      linear_combination (β i - β i ^ 3) * h0 + β i ^ 2 * h2 - β i ^ 2 * h1
    · rw [hSdef, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have e1 : ∑ w, q w * (1 + β i * φ w) * (β i * φ w - β i ^ 2) ^ 2 =
          β i ^ 2 * (∑ w, q w * (1 + β i * φ w) * φ w ^ 2) - β i ^ 4 := by
        simp only [Fintype.sum_bool]
        linear_combination (-2 * β i ^ 3 + β i ^ 5) * h0 - 2 * β i ^ 4 * h2 + β i ^ 4 * h1
      have e2 : ∑ w, q w * (1 + β i * φ w) * φ w ^ 2 ≤ B := by
        calc _ ≤ ∑ w, q w * (1 + β i * φ w) * B :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hB w) (mul_nonneg (hq w) (hβ i w))
          _ = B := by
              rw [Fintype.sum_bool]
              linear_combination B * h1 + B * β i * h0
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left e2 (sq_nonneg (β i)), pow_nonneg (sq_nonneg (β i)) 2]
    · have hW' : ∑ i, β i * φ (W i) < S / 2 := not_le.1 hW
      rw [Finset.sum_sub_distrib, ← hSdef, ← sq_abs (_ - S)]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [abs_sub_comm]
      exact (by linarith : S / 2 ≤ S - ∑ i, β i * φ (W i)).trans (le_abs_self _)
  have hsum : ∑ W : Fin m → Bool, ∏ i, q (W i) = 1 := by
    rw [sum_words fun _ w => q w]
    simp [h1]
  have key : ∀ W : Fin m → Bool, ∏ i, q (W i) - (if A W then ∏ i, q (W i) else 0) -
      (if ¬ A W then ∏ i, (q (W i) * (1 + β i * φ (W i))) else 0) ≤
      max (∏ i, q (W i) - ∏ i, (q (W i) * (1 + β i * φ (W i)))) 0 := by
    intro W
    by_cases hA : A W
    · rw [ite_eq_left hA, ite_eq_right (not_not.2 hA)]
      exact le_max_of_le_right (by linarith)
    · rw [ite_eq_right hA, ite_eq_left hA]
      exact le_max_of_le_left (by linarith)
  have h5 := Finset.sum_le_sum fun W (_ : W ∈ Finset.univ) => key W
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum] at h5
  have e3 : 4 * (1 + B) / S = S / (S / 2) ^ 2 + B * S / (S / 2) ^ 2 := by field_simp; ring
  rw [e3]
  exact le_trans (by linarith) h5

/-! ## The normalized function on the letters -/

/-- The function `φ` with `φ(0) = √(ϖ_1 / ϖ_0)` and `φ(1) = -√(ϖ_0 / ϖ_1)`. -/
noncomputable def letterSign (a b : ℝ) (w : Bool) : ℝ :=
  if w then -√(letterLaw a b false / letterLaw a b true) else √(letterLaw a b true / letterLaw a b false)

theorem letterLaw_pos {a b : ℝ} (ha1 : a < 1) (hb1 : b < 1) (w : Bool) : 0 < letterLaw a b w := by
  have h : 0 < 1 - (a + b - 1) := by linarith
  cases w <;> simp only [letterLaw, ite_true, Bool.false_eq_true, ite_false]
  · exact div_pos (by linarith) h
  · exact div_pos (by linarith) h

section

variable {a b : ℝ} (ha1 : a < 1) (hb1 : b < 1)

include ha1 hb1

theorem kappa_ne_one' : a + b - 1 ≠ 1 := fun h => by linarith

theorem letterSign_sq (w : Bool) : letterLaw a b w * letterSign a b w ^ 2 = letterLaw a b (!w) := by
  have h1 := letterLaw_pos ha1 hb1 true
  have h2 := letterLaw_pos ha1 hb1 false
  cases w <;> simp only [letterSign, ite_true, Bool.false_eq_true, ite_false, neg_sq, Bool.not_true, Bool.not_false]
  · rw [Real.sq_sqrt (by positivity)]; field_simp
  · rw [Real.sq_sqrt (by positivity)]; field_simp

theorem letterSign_mul : letterSign a b true * letterSign a b false = -1 := by
  have h1 := letterLaw_pos ha1 hb1 true
  have h2 := letterLaw_pos ha1 hb1 false
  simp only [letterSign, ite_true, Bool.false_eq_true, ite_false]
  rw [neg_mul, ← Real.sqrt_mul (by positivity)]
  rw [show letterLaw a b false / letterLaw a b true * (letterLaw a b true / letterLaw a b false) = 1 by field_simp,
    Real.sqrt_one]

theorem letterSign_ne_zero (w : Bool) : letterSign a b w ≠ 0 := by
  have h := letterSign_mul ha1 hb1
  cases w
  · exact fun hc => by rw [hc, mul_zero] at h; norm_num at h
  · exact fun hc => by rw [hc, zero_mul] at h; norm_num at h

/-- The matrix `K ^ 0 = 1` in terms of `φ`. -/
theorem delta_eq (u w : Bool) : (if u = w then (1 : ℝ) else 0) =
    letterLaw a b w * (1 + letterSign a b u * letterSign a b w) := by
  have h1 := letterLaw_sum (kappa_ne_one' ha1 hb1)
  have h2 := letterSign_sq ha1 hb1 true
  have h3 := letterSign_sq ha1 hb1 false
  have h4 := letterSign_mul ha1 hb1
  simp only [Bool.not_true, Bool.not_false] at h2 h3
  cases u <;> cases w <;> simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false]
  · linear_combination -h1 - h3
  · linear_combination (-letterLaw a b true) * h4
  · linear_combination (-letterLaw a b false) * h4
  · linear_combination -h1 - h2

theorem letterSign_mean : ∑ w, letterLaw a b w * letterSign a b w = 0 := by
  have h2 := letterSign_sq ha1 hb1 true
  have h4 := letterSign_mul ha1 hb1
  simp only [Bool.not_true] at h2
  rw [Fintype.sum_bool]
  linear_combination (letterLaw a b true * letterSign a b true) * h4 - letterSign a b false * h2

theorem letterSign_second : ∑ w, letterLaw a b w * letterSign a b w ^ 2 = 1 := by
  rw [Fintype.sum_bool, letterSign_sq ha1 hb1, letterSign_sq ha1 hb1, add_comm]
  exact letterLaw_sum (kappa_ne_one' ha1 hb1)

/-- The relation `K φ = κ φ`. -/
theorem letterKernel_sign (u : Bool) :
    ∑ w, letterKernel a b u w * letterSign a b w = (a + b - 1) * letterSign a b u := by
  have h0 := letterSign_mean ha1 hb1
  obtain ⟨h1, h2⟩ := letterLaw_mul (kappa_ne_one' ha1 hb1)
  rw [Fintype.sum_bool] at h0 ⊢
  cases u <;> simp only [letterKernel, ite_true, Bool.false_eq_true, ite_false] <;>
    linear_combination (1 - (a + b - 1)) * h0 - letterSign a b true * h1 - letterSign a b false * h2

/-- The entries of `K ^ r` as weights with a density. -/
theorem letterKernel_pow_density (r : ℕ) (u w : Bool) : (letterKernel a b ^ r) u w =
    letterLaw a b w * (1 + (a + b - 1) ^ r * letterSign a b u * letterSign a b w) := by
  rw [letterKernel_pow (kappa_ne_one' ha1 hb1), delta_eq ha1 hb1]
  ring

end

end CutoffRuleCellularAutomatonDriven
