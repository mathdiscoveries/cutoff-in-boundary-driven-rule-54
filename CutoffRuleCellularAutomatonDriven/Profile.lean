/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Bias
public import CutoffRuleCellularAutomatonDriven.RandomBits

/-!
# The distance follows the normal profile

Let `a, b ∈ [0, 1)` with `0 < |a + b - 1| < 1`. For long rows the distance `d_x(t)` in the base order is close to
`normalDist (biasSum J)`, where `J` is the integer part of `J*_x(t) = (t - c(x) + ϖ_1 m) / 2`, or `0` if this is negative.
The approximation is uniform in the start `x` and in the time `t`.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

variable {m : ℕ}

/-- The number `J*_x(t) = (t - c(x) + ϖ_1 m) / 2`. -/
noncomputable def centre (a b : ℝ) (x : State (m + 1)) (t : ℕ) : ℝ :=
  ((t : ℝ) - clock x + letterLaw a b true * m) / 2

/-- This and the next statement are weaker forms of Corollary 4, from Chebyshev's inequality. They are enough for
Proposition 7. -/
theorem startDist_le_of_early (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hκ : |a + b - 1| < 1) (x : State (m + 1)) (t J : ℕ) {h : ℝ} (hh : 1 ≤ h) (hJ : J ≤ centre a b x t - h) :
    rateStartDist a b (baseOrder m) (Equiv.refl _) x t ≤ wordDist a b J (word x) + 3 * (m / h ^ 2) := by
  classical
  have hne : a + b - 1 ≠ 1 := fun hc => by rw [hc, abs_one] at hκ; exact lt_irrefl _ hκ
  refine (startDist_le_wordDist hm ha ha1 hb hb1 hκ x t J).trans (add_le_add le_rfl ?_)
  let B : (Fin m → Bool) → Prop := fun W => (tailSum W : ℝ) ≤ letterLaw a b true * m - 2 * h
  calc earlyWeight a b J x t ≤ ∑ y : State (m + 1), (if B (word y) then eqLaw a b y else 0) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h0 := eqLaw_nonneg ha1 hb1 y
        by_cases h1 : t + clock y < 2 * J + clock x
        · have h2 : B (word y) := by
            change (tailSum (word y) : ℝ) ≤ letterLaw a b true * m - 2 * h
            have h3 : (tailSum (word y) : ℝ) ≤ clock y := by
              rw [clock_eq]; exact_mod_cast Nat.le_add_left _ _
            have h4 : (t : ℝ) + clock y < 2 * J + clock x := by exact_mod_cast h1
            unfold centre at hJ
            linarith
          rw [ite_eq_left h1, ite_eq_left h2]
          unfold classWeight
          split_ifs
          · exact le_rfl
          · exact h0
        · rw [ite_eq_right h1]
          split_ifs
          · exact h0
          · exact le_rfl
    _ ≤ 3 * ∑ W, (if B W then wordLaw a b W else 0) := sum_states_le ha1 hb1 hm B
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (letterSum_tail ha1 hb1 hne hm hh B fun W hW => ?_) (by norm_num)
        have hW' : (tailSum W : ℝ) ≤ letterLaw a b true * m - 2 * h := hW
        rw [abs_sub_comm]
        exact (by linarith : 2 * h ≤ letterLaw a b true * m - tailSum W).trans (le_abs_self _)

theorem wordDist_le_of_late (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hκ : |a + b - 1| < 1) (x : State (m + 1)) (t J : ℕ) {h : ℝ} (hh : 1 ≤ h) (hJ : centre a b x t + h ≤ J) :
    wordDist a b J (word x) ≤ rateStartDist a b (baseOrder m) (Equiv.refl _) x t + m / h ^ 2 := by
  classical
  have hne : a + b - 1 ≠ 1 := fun hc => by rw [hc, abs_one] at hκ; exact lt_irrefl _ hκ
  refine (wordDist_le_startDist hm ha ha1 hb hb1 hκ x t J).trans (add_le_add le_rfl ?_)
  refine letterSum_tail ha1 hb1 hne hm hh (fun W => 2 * J + clock x < t + tailSum W) fun W hW => ?_
  have hW' : 2 * (J : ℝ) + clock x < t + tailSum W := by exact_mod_cast hW
  unfold centre at hJ
  exact (by linarith : 2 * h ≤ (tailSum W : ℝ) - letterLaw a b true * m).trans (le_abs_self _)

/-- Proposition 7. -/
theorem startDist_profile {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (hκ : a + b - 1 ≠ 0)
    (hκ1 : |a + b - 1| < 1) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 1 ≤ m →
      ∀ (x : State (m + 1)) (t : ℕ), |rateStartDist a b (baseOrder m) (Equiv.refl _) x t -
        normalDist (biasSum a b ⌊centre a b x t⌋₊ (word x))| ≤ ε := by
  have hC := stepConst_pos ha1 hb1 hκ
  set C := stepConst a b with hCdef
  obtain ⟨N₁, hN₁⟩ := wordDist_profile ha ha1 hb hb1 hκ (ε := ε / 4) (by positivity)
  set e := min 1 (ε / 4) with he
  have he0 : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have heε : e ≤ ε / 4 := min_le_right _ _
  set η := min (1 / 2) (e / (4 * C)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η * C ≤ e / 4 := by
    have : η ≤ e / (4 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (tendsto_normalDist.eventually_const_lt (show 1 - ε < 1 by linarith))
  have hlo : 0 < signMin a b * (a + b - 1) ^ 2 := mul_pos (signMin_pos ha1 hb1) (sq_pos_of_ne_zero hκ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (max (max (1 / η) (12 / (η ^ 2 * ε))) (max (8 * C / e)
    (max (s₀ / (signMin a b * (a + b - 1) ^ 2)) 3)))
  refine ⟨max N₁ N₂, fun m hNm hm x t => ?_⟩
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmN : ((N₂ : ℕ) : ℝ) ≤ m := Nat.cast_le.2 ((le_max_right _ _).trans hNm)
  have hbig := hN₂.trans hmN
  have m1 : 1 ≤ η * m := by
    have : 1 / η ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hbig
    rw [div_le_iff₀ hη0] at this
    linarith
  have m2 : 3 * (m / (η * m) ^ 2) ≤ ε / 4 := by
    have : 12 / (η ^ 2 * ε) ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hbig
    rw [div_le_iff₀ (by positivity)] at this
    rw [show 3 * (m / (η * m) ^ 2) = 3 / (η ^ 2 * m) by field_simp, div_le_iff₀ (by positivity)]
    nlinarith
  have m2' : m / (η * m) ^ 2 ≤ ε / 4 := by
    have : 0 ≤ m / (η * m) ^ 2 := by positivity
    linarith
  have m3 : 8 * C / e ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
  have m4 : s₀ / (signMin a b * (a + b - 1) ^ 2) ≤ m :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hbig
  have hfrac : (η * m + 2) * (C / m) ≤ e / 2 := by
    have h1 : 2 * (C / m) ≤ e / 4 := by
      rw [div_le_iff₀ he0] at m3
      rw [← mul_div_assoc, div_le_iff₀ hm0]
      linarith
    have h2 : η * m * (C / m) = η * C := by field_simp
    rw [add_mul, h2]
    linarith
  have hword := fun J => abs_le.1 (hN₁ m ((le_max_left _ _).trans hNm) hm (word x) J)
  -- a step of at most `η m + 2` changes the profile by at most `ε / 4`
  have hstep : ∀ J J' : ℕ, J ≤ J' → (J' : ℝ) ≤ J + (η * m + 2) →
      normalDist (biasSum a b J (word x)) ≤ normalDist (biasSum a b J' (word x)) + ε / 4 := by
    intro J J' h1 h2
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    push_cast at h2
    have h3 := biasSum_add ha ha1 hb hb1 hκ hm J j (word x)
    have h4 : (j : ℝ) * (C / m) ≤ e / 2 :=
      (mul_le_mul_of_nonneg_right (by linarith : (j : ℝ) ≤ η * m + 2) (by positivity)).trans hfrac
    have h5 := biasSum_nonneg a b J (word x)
    refine (normalDist_ratio he0.le ?_).trans (add_le_add le_rfl heε)
    have h6 : (1 - e / 2) * biasSum a b J (word x) ≤ biasSum a b (J + j) (word x) :=
      (mul_le_mul_of_nonneg_right (by linarith) h5).trans h3
    have h7 : 1 ≤ (1 + e) * (1 - e / 2) := by nlinarith
    calc biasSum a b J (word x) ≤ (1 + e) * (1 - e / 2) * biasSum a b J (word x) := le_mul_of_one_le_left h5 h7
      _ = (1 + e) * ((1 - e / 2) * biasSum a b J (word x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by linarith)
  set c := centre a b x t with hc
  have hfl : c < ⌊c⌋₊ + 1 := Nat.lt_floor_add_one c
  rw [abs_le]
  constructor
  · -- the lower bound
    set J := ⌈c + η * m⌉₊ with hJ
    have h1 : c + η * m ≤ J := Nat.le_ceil _
    have h2 : ⌊c⌋₊ ≤ J := by
      rcases le_total 0 c with h | h
      · exact Nat.cast_le.1 ((Nat.floor_le h).trans (by linarith : c ≤ (J : ℝ)))
      · rw [Nat.floor_of_nonpos h]; exact Nat.zero_le _
    have h3 : (J : ℝ) ≤ ⌊c⌋₊ + (η * m + 2) := by
      rcases le_total 0 (c + η * m) with h | h
      · have := Nat.ceil_lt_add_one h
        linarith
      · rw [hJ, Nat.ceil_eq_zero.2 h]
        push_cast
        have : (0 : ℝ) ≤ ⌊c⌋₊ := Nat.cast_nonneg _
        linarith
    have h4 := wordDist_le_of_late hm ha ha1.le hb hb1.le hκ1 x t J m1 h1
    have h5 := hstep _ _ h2 h3
    have h6 := (hword J).1
    linarith
  · -- the upper bound
    rcases le_total (η * m) c with h | h
    · set J := ⌊c - η * m⌋₊ with hJ
      have h1 : (J : ℝ) ≤ c - η * m := Nat.floor_le (by linarith)
      have h2 : J ≤ ⌊c⌋₊ := Nat.floor_le_floor (by linarith)
      have h3 : ((⌊c⌋₊ : ℕ) : ℝ) ≤ J + (η * m + 2) := by
        have a1 : ((⌊c⌋₊ : ℕ) : ℝ) ≤ c := Nat.floor_le (by linarith)
        have a2 : c - η * m < J + 1 := Nat.lt_floor_add_one _
        linarith
      have h4 := startDist_le_of_early hm ha ha1.le hb hb1.le hκ1 x t J m1 h1
      have h5 := hstep _ _ h2 h3
      have h6 := (hword J).2
      linarith
    · have h1 := startDist_le_one hm ha ha1.le hb hb1.le hκ1 x t
      have h2 : ⌊c⌋₊ / m = 0 := by
        refine Nat.div_eq_of_lt ?_
        rw [Nat.floor_lt' (by omega)]
        nlinarith
      have h3 := le_biasSum a b ha ha1 hb hb1 ⌊c⌋₊ (word x)
      rw [h2, zero_add, pow_one] at h3
      have h4 : s₀ ≤ biasSum a b ⌊c⌋₊ (word x) := by
        rw [div_le_iff₀ hlo] at m4
        exact m4.trans h3
      have h5 := hs₀ _ h4
      linarith

end CutoffRuleCellularAutomatonDriven
