/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Words
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Sums over words with product weights

For a finite product of weights on the two bits, each with total weight `1`, the sum of centred functions of the separate
letters has mean `0`, and its second moment is the sum of the second moments. Chebyshev's inequality then bounds the
weights that appear in the comparison of the row with the word process.
-/

@[expose] public section

namespace CutoffRuleCellularAutomatonDriven

/-- A sum over words, split off at the first letter. -/
theorem sum_cons {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ W, F W = ∑ v : Bool, ∑ W : Fin m → Bool, F (Fin.cons v W) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

theorem product_moments {m : ℕ} (q g : Fin m → Bool → ℝ) (h1 : ∀ i, ∑ w, q i w = 1)
    (h0 : ∀ i, ∑ w, q i w * g i w = 0) :
    (∑ W : Fin m → Bool, ∏ i, q i (W i) = 1) ∧ (∑ W : Fin m → Bool, (∏ i, q i (W i)) * ∑ i, g i (W i) = 0) ∧
    ∑ W : Fin m → Bool, (∏ i, q i (W i)) * (∑ i, g i (W i)) ^ 2 = ∑ i, ∑ w, q i w * g i w ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨a1, a2, a3⟩ := ih (fun i => q i.succ) (fun i => g i.succ) (fun i => h1 _) fun i => h0 _
    have b1 := h1 0
    have b2 := h0 0
    rw [Fintype.sum_bool] at b1 b2
    refine ⟨?_, ?_, ?_⟩
    · rw [sum_cons]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, a1, mul_one]
      exact h1 0
    · rw [sum_cons]
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have : ∀ v, ∑ W : Fin m → Bool, (q 0 v * ∏ i, q i.succ (W i)) * (g 0 v + ∑ i, g i.succ (W i)) =
          q 0 v * g 0 v * ∑ W : Fin m → Bool, ∏ i, q i.succ (W i) +
            q 0 v * ∑ W : Fin m → Bool, (∏ i, q i.succ (W i)) * ∑ i, g i.succ (W i) := fun v => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun W _ => by ring
      simp only [this, a1, a2, mul_one, mul_zero, add_zero]
      exact h0 0
    · rw [sum_cons]
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have : ∀ v, ∑ W : Fin m → Bool, (q 0 v * ∏ i, q i.succ (W i)) * (g 0 v + ∑ i, g i.succ (W i)) ^ 2 =
          q 0 v * g 0 v ^ 2 * ∑ W : Fin m → Bool, ∏ i, q i.succ (W i) +
            2 * (q 0 v * g 0 v) * ∑ W : Fin m → Bool, (∏ i, q i.succ (W i)) * ∑ i, g i.succ (W i) +
            q 0 v * ∑ W : Fin m → Bool, (∏ i, q i.succ (W i)) * (∑ i, g i.succ (W i)) ^ 2 := fun v => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun W _ => by ring
      simp only [this, a1, a2, a3, mul_one, mul_zero, add_zero, Finset.sum_add_distrib, ← Finset.sum_mul, h1 0,
        one_mul]

/-- Chebyshev's inequality for a sum of centred functions of the letters. -/
theorem product_chebyshev {m : ℕ} (q g : Fin m → Bool → ℝ) (hq : ∀ i w, 0 ≤ q i w) (h1 : ∀ i, ∑ w, q i w = 1)
    (h0 : ∀ i, ∑ w, q i w * g i w = 0) {V : ℝ} (hV : ∑ i, ∑ w, q i w * g i w ^ 2 ≤ V) {h : ℝ} (hh : 0 < h)
    (B : (Fin m → Bool) → Prop) [DecidablePred B] (hB : ∀ W, B W → h ^ 2 ≤ (∑ i, g i (W i)) ^ 2) :
    ∑ W, (if B W then ∏ i, q i (W i) else 0) ≤ V / h ^ 2 := by
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine (Finset.sum_le_sum fun W _ => ?_).trans ((product_moments q g h1 h0).2.2.le.trans hV)
  have hp : 0 ≤ ∏ i, q i (W i) := Finset.prod_nonneg fun _ _ => hq _ _
  split_ifs with hW
  · exact mul_le_mul_of_nonneg_left (hB W hW) hp
  · rw [zero_mul]; positivity

/-- The centred letters of the sum `W_1 + ⋯ + W_(m-1)`. -/
noncomputable def centredLetter (a b : ℝ) {m : ℕ} (i : Fin m) (w : Bool) : ℝ :=
  if i.val = 0 then 0 else (if w then 1 else 0) - letterLaw a b true

theorem centredLetter_mean {a b : ℝ} (h : a + b - 1 ≠ 1) {m : ℕ} (i : Fin m) :
    ∑ w, letterLaw a b w * centredLetter a b i w = 0 := by
  have h3 := letterLaw_sum h
  rw [Fintype.sum_bool]
  unfold centredLetter
  by_cases hi : i.val = 0
  · simp only [ite_eq_left hi]
    ring
  · simp only [ite_eq_right hi, ite_true, Bool.false_eq_true, ite_false]
    linear_combination (- letterLaw a b true) * h3

theorem centredLetter_sq {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h : a + b - 1 ≠ 1) {m : ℕ} (i : Fin m) :
    ∑ w, letterLaw a b w * centredLetter a b i w ^ 2 ≤ 1 := by
  have h3 := letterLaw_sum h
  have h1 := letterLaw_nonneg ha1 hb1 true
  have h2 := letterLaw_nonneg ha1 hb1 false
  rw [Fintype.sum_bool]
  unfold centredLetter
  by_cases hi : i.val = 0
  · simp only [ite_eq_left hi]
    norm_num
  · simp only [ite_eq_right hi, ite_true, Bool.false_eq_true, ite_false]
    have e : letterLaw a b false = 1 - letterLaw a b true := by linarith
    rw [e] at h2 ⊢
    nlinarith

theorem sum_centredLetter {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (W : Fin m → Bool) :
    ∑ i, centredLetter a b i (W i) = (tailSum W : ℝ) - (m - 1) * letterLaw a b true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [tailSum]
  simp only [Fin.sum_univ_succ, centredLetter, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ite_true, ite_false,
    zero_add, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    cases W i.succ <;> simp
  · ring

/-- The weight of a set of words whose letter sums `W_1 + ⋯ + W_(m-1)` differ from `ϖ_1 m` by at least `2 r`, where `r ≥ 1`. -/
theorem letterSum_tail {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h : a + b - 1 ≠ 1) {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : 1 ≤ r) (B : (Fin m → Bool) → Prop) [DecidablePred B]
    (hB : ∀ W, B W → 2 * r ≤ |(tailSum W : ℝ) - letterLaw a b true * m|) :
    ∑ W, (if B W then wordLaw a b W else 0) ≤ m / r ^ 2 := by
  have h3 := letterLaw_sum h
  have h1 := letterLaw_nonneg ha1 hb1 true
  have h2 := letterLaw_nonneg ha1 hb1 false
  refine product_chebyshev (fun _ => letterLaw a b) (fun i => centredLetter a b i)
    (fun _ w => letterLaw_nonneg ha1 hb1 w) (fun _ => by rw [Fintype.sum_bool, h3])
    (fun i => centredLetter_mean h i) ?_ (by linarith) B fun W hW => ?_
  · refine (Finset.sum_le_sum fun i _ => centredLetter_sq ha1 hb1 h i).trans ?_
    simp
  · have h4 := hB W hW
    rw [sum_centredLetter hm, ← sq_abs ((tailSum W : ℝ) - _)]
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    have h5 : (tailSum W : ℝ) - letterLaw a b true * m =
        ((tailSum W : ℝ) - (m - 1) * letterLaw a b true) + (- letterLaw a b true) := by ring
    have h6 := abs_add_le ((tailSum W : ℝ) - (m - 1) * letterLaw a b true) (- letterLaw a b true)
    rw [← h5, abs_neg, abs_of_nonneg h1] at h6
    linarith

/-- A state is determined by its word and `ρ ≤ 2`, so the states over a set of words weigh at most three times as much. -/
theorem sum_states_le {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) {m : ℕ} (hm : 1 ≤ m) (B : (Fin m → Bool) → Prop)
    [DecidablePred B] : ∑ y : State (m + 1), (if B (word y) then eqLaw a b y else 0) ≤
      3 * ∑ W, (if B W then wordLaw a b W else 0) := by
  have h0 : ∀ W : Fin m → Bool, 0 ≤ (if B W then wordLaw a b W else 0) := fun W => by
    split_ifs
    · exact wordLaw_nonneg ha1 hb1 W
    · exact le_rfl
  have h1 : ∑ y : State (m + 1), (if B (word y) then eqLaw a b y else 0) =
      ∑ q ∈ (Finset.univ : Finset (State (m + 1))).image (fun y => (word y, rho y)),
        (if B q.1 then wordLaw a b q.1 else 0) := by
    rw [Finset.sum_image fun x _ y _ hxy => pair_injective hm hxy]
    rfl
  rw [h1]
  calc _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin m → Bool)) ×ˢ Finset.range 3, (if B q.1 then wordLaw a b q.1 else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => h0 q.1
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hq
        have := rho_le_two hm y
        exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by simp only; omega)⟩
    _ = _ := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
        norm_num

end CutoffRuleCellularAutomatonDriven
