/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Words

/-!
# Comparison with the word process

Consider a row of `m + 1 ≥ 2` cells in the base order, rates `a, b ∈ [0, 1]` with `|a + b - 1| < 1`, a start `x`, a time `t`
and a number `J` of steps of the word process. The distance `d_x(t)` is at most the distance `D_x(J)` of the word process
from the product law plus the weight `earlyWeight` of certain states, and `D_x(J)` is at most `d_x(t)` plus the weight
`lateWeight` of certain words.
-/

@[expose] public section

namespace CutoffRuleCellularAutomatonDriven

variable {m : ℕ}

/-- The distance `D_x(J)` of the word process after `J` steps from the word `u` to the product law: the sum of the positive
parts of the differences. -/
noncomputable def wordDist (a b : ℝ) (J : ℕ) (u : Fin m → Bool) : ℝ :=
  ∑ W, max (wordLaw a b W - wordKernel a b J u W) 0

/-- The weight in (U): the states `y` of the class occupied at time `t` with `t + c(y) < 2 J + c(x)`. -/
noncomputable def earlyWeight (a b : ℝ) (J : ℕ) (x : State (m + 1)) (t : ℕ) : ℝ :=
  ∑ y : State (m + 1), if t + clock y < 2 * J + clock x then classWeight a b (clock x + t) y else 0

/-- The weight in (L): the words `W` with `2 J + c(x) < t + W_1 + ⋯ + W_(m-1)`. -/
noncomputable def lateWeight (a b : ℝ) (J : ℕ) (x : State (m + 1)) (t : ℕ) : ℝ :=
  ∑ W : Fin m → Bool, if 2 * J + clock x < t + tailSum W then wordLaw a b W else 0

/-- The claim in the proof of (U). -/
theorem late_sum_le (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (N : ℕ)
    (W : Fin m → Bool) (s : ℕ) (j : State (m + 1) → ℕ) (hj : ∀ y, clock y % 2 = s % 2 → N ≤ s + clock y →
      s + clock y = N + 2 * j y) :
    ∑ y : State (m + 1), (if clock y % 2 = s % 2 ∧ N ≤ s + clock y then wordKernel a b (j y) W (word y) else 0) ≤ 1 := by
  obtain ⟨z, hz, hz0⟩ := exists_section hm W
  have hcz : clock z = tailSum W := by rw [clock_eq, hz0, hz, zero_add]
  subst hz
  by_cases hs : N ≤ s + clock z
  · calc _ ≤ ∑ y, (rateKernel a b (baseOrder m) ^ (s + clock z - N)) z y := by
          refine Finset.sum_le_sum fun y _ => ?_
          split_ifs with h
          · rw [(kernel_pow hm a b _ z y).1 (j y) (by have := hj y h.1 h.2; omega)]
          · exact rateKernel_pow_nonneg ha ha1 hb hb1 _ _ _ _
      _ = 1 := rateKernel_pow_sum _ _ _ _ _
  · have key : ∀ y, (if clock y % 2 = s % 2 ∧ N ≤ s + clock y then wordKernel a b (j y) (word z) (word y) else 0) ≠ 0 →
        word y = word z ∧ s + clock y = N := by
      intro y hy
      by_cases h : clock y % 2 = s % 2 ∧ N ≤ s + clock y
      · rw [ite_eq_left h] at hy
        have e := hj y h.1 h.2
        rcases Nat.eq_zero_or_pos (j y) with h0 | h0
        · rw [h0, wordKernel_zero] at hy
          refine ⟨?_, by omega⟩
          by_contra hc
          exact hy (ite_eq_right fun h => hc h.symm)
        · have := clock_le_of_wordKernel_ne_zero hm a b h0 hy
          omega
      · exact absurd (ite_eq_right h) hy
    by_cases hex : ∃ y, (if clock y % 2 = s % 2 ∧ N ≤ s + clock y then
        wordKernel a b (j y) (word z) (word y) else 0) ≠ 0
    · obtain ⟨y, hy⟩ := hex
      obtain ⟨h1, h2⟩ := key y hy
      rw [Finset.sum_eq_single y]
      · split_ifs with h
        · rw [← wordKernel_sum a b (j y) (word z)]
          exact Finset.single_le_sum (fun w _ => wordKernel_nonneg ha ha1 hb hb1 _ _ w) (Finset.mem_univ _)
        · exact zero_le_one
      · intro y' _ hne
        by_contra hc
        obtain ⟨h3, h4⟩ := key y' hc
        exact hne (eq_of_word_clock hm (h3.trans h1.symm) (by omega))
      · exact fun h => absurd (Finset.mem_univ _) h
    · push Not at hex
      rw [Finset.sum_eq_zero fun y _ => hex y]
      exact zero_le_one

/-- Proposition 3 (U). -/
theorem startDist_le_wordDist (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hκ : |a + b - 1| < 1) (x : State (m + 1)) (t J : ℕ) :
    rateStartDist a b (baseOrder m) (Equiv.refl _) x t ≤ wordDist a b J (word x) + earlyWeight a b J x t := by
  have h1 : a + b - 1 ≠ 1 := fun hc => by rw [hc, abs_one] at hκ; exact lt_irrefl _ hκ
  rw [startDist_eq_pos hm hκ]
  set s := clock x + t with hs
  set N := 2 * J + 2 * clock x with hN
  let j : State (m + 1) → ℕ := fun y => (s + clock y - N) / 2
  have hj : ∀ y : State (m + 1), clock y % 2 = s % 2 → N ≤ s + clock y → s + clock y = N + 2 * j y := by
    intro y h2 h3
    change _ = N + 2 * ((s + clock y - N) / 2)
    omega
  have main : ∀ y : State (m + 1),
      max (classWeight a b s y - (rateKernel a b (baseOrder m) ^ t) x y) 0 ≤
        ∑ W, max (wordLaw a b W - wordKernel a b J (word x) W) 0 *
          (if clock y % 2 = s % 2 ∧ N ≤ s + clock y then wordKernel a b (j y) W (word y) else 0) +
        if t + clock y < 2 * J + clock x then classWeight a b s y else 0 := by
    intro y
    have hpos : 0 ≤ ∑ W, max (wordLaw a b W - wordKernel a b J (word x) W) 0 *
          (if clock y % 2 = s % 2 ∧ N ≤ s + clock y then wordKernel a b (j y) W (word y) else 0) := by
      refine Finset.sum_nonneg fun W _ => mul_nonneg (le_max_right _ _) ?_
      split_ifs
      · exact wordKernel_nonneg ha ha1 hb hb1 _ _ _
      · exact le_rfl
    have hP := rateKernel_pow_nonneg ha ha1 hb hb1 (baseOrder m) t x y
    have hc := classWeight_nonneg ha1 hb1 s y
    by_cases h2 : t + clock y < 2 * J + clock x
    · rw [ite_eq_left h2]
      exact max_le (by linarith) (by linarith)
    · rw [ite_eq_right h2, add_zero]
      refine max_le ?_ hpos
      by_cases h3 : clock y % 2 = s % 2
      · have h4 : N ≤ s + clock y := by omega
        have h5 := hj y h3 h4
        rw [classWeight, ite_eq_left h3, eqLaw_eq, (kernel_pow hm a b t x y).1 (J + j y) (by omega), ← wordKernel_add,
          ← wordLaw_stationary h1 (j y), ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun W _ => ?_
        rw [ite_eq_left ⟨h3, h4⟩, ← sub_mul]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (wordKernel_nonneg ha ha1 hb hb1 _ _ _)
      · rw [classWeight, ite_eq_right h3]
        linarith
  refine (Finset.sum_le_sum fun y _ => main y).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  refine add_le_add ?_ le_rfl
  refine Finset.sum_le_sum fun W _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (le_max_right _ _) (late_sum_le hm ha ha1 hb hb1 N W s j hj)

/-- Proposition 3 (L). -/
theorem wordDist_le_startDist (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hκ : |a + b - 1| < 1) (x : State (m + 1)) (t J : ℕ) :
    wordDist a b J (word x) ≤ rateStartDist a b (baseOrder m) (Equiv.refl _) x t + lateWeight a b J x t := by
  rw [startDist_eq_pos hm hκ]
  set s := clock x + t with hs
  choose z hz hz0 using exists_section (m := m) hm
  have hcz : ∀ W, clock (z W) = tailSum W := fun W => by rw [clock_eq, hz0, hz, zero_add]
  let G : State (m + 1) → (Fin m → Bool) → ℝ := fun y W =>
    if t + tailSum W ≤ 2 * J + clock x then (rateKernel a b (baseOrder m) ^ (2 * J + clock x - tailSum W - t)) y (z W)
    else 0
  have hG0 : ∀ y W, 0 ≤ G y W := by
    intro y W
    change 0 ≤ ite _ _ _
    split_ifs
    · exact rateKernel_pow_nonneg ha ha1 hb hb1 _ _ _ _
    · exact le_rfl
  have hG : ∀ y, ∑ W, G y W ≤ 1 := by
    intro y
    by_cases hJ : ∃ J', 2 * J + clock x = 2 * J' + t + clock y
    · obtain ⟨J', hJ'⟩ := hJ
      rw [← wordKernel_sum a b J' (word y)]
      refine Finset.sum_le_sum fun W _ => ?_
      change ite _ _ _ ≤ _
      split_ifs with h
      · rw [(kernel_pow hm a b _ y (z W)).1 J' (by rw [hcz]; omega), hz]
      · exact wordKernel_nonneg ha ha1 hb hb1 _ _ _
    · rw [Finset.sum_eq_zero]
      · exact zero_le_one
      · intro W _
        change ite _ _ _ = _
        split_ifs with h
        · refine (kernel_pow hm a b _ y (z W)).2 fun J' hJ' => hJ ⟨J', ?_⟩
          rw [hcz] at hJ'
          omega
        · rfl
  have main : ∀ W, max (wordLaw a b W - wordKernel a b J (word x) W) 0 ≤
      ∑ y, max (classWeight a b s y - (rateKernel a b (baseOrder m) ^ t) x y) 0 * G y W +
        if 2 * J + clock x < t + tailSum W then wordLaw a b W else 0 := by
    intro W
    have hpos : 0 ≤ ∑ y, max (classWeight a b s y - (rateKernel a b (baseOrder m) ^ t) x y) 0 * G y W :=
      Finset.sum_nonneg fun y _ => mul_nonneg (le_max_right _ _) (hG0 y W)
    have hK := wordKernel_nonneg ha ha1 hb hb1 J (word x) W
    have hL := wordLaw_nonneg ha1 hb1 W
    by_cases h : 2 * J + clock x < t + tailSum W
    · rw [ite_eq_left h]
      exact max_le (by linarith) (by linarith)
    · rw [ite_eq_right h, add_zero]
      refine max_le ?_ hpos
      have hle : t + tailSum W ≤ 2 * J + clock x := by omega
      have e1 : wordLaw a b W = ∑ y, classWeight a b s y * G y W := by
        simp only [G, ite_eq_left hle]
        rw [classWeight_pow hm hκ, classWeight, ite_eq_left (by rw [hcz]; omega), eqLaw_eq, hz]
      have e2 : wordKernel a b J (word x) W = ∑ y, (rateKernel a b (baseOrder m) ^ t) x y * G y W := by
        simp only [G, ite_eq_left hle]
        rw [← Matrix.mul_apply, ← pow_add, (kernel_pow hm a b _ x (z W)).1 J (by rw [hcz]; omega), hz]
      rw [e1, e2, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hG0 y W)
  refine (Finset.sum_le_sum fun W _ => main W).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  refine add_le_add ?_ le_rfl
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (le_max_right _ _) (hG y)

end CutoffRuleCellularAutomatonDriven
