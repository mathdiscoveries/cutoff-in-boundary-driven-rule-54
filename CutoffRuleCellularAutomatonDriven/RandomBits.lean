/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Equilibrium

/-!
# Random bits: the class is read off the last cell

The right wall is `1`, so the last cell flips in every sweep. For the rates `1/2`, `1/2` and a row of `m + 1 ≥ 2` cells
every state of the right parity can be reached from every state. So for each relabelling `h` of an update order the parity
of `c(h x)` and the last cell of `x` differ by a constant. This identifies the general equilibrium law for the rates
`p`, `p` with `p < 1` with the uniform law `classLaw`.
-/

@[expose] public section

namespace CutoffRuleCellularAutomatonDriven

variable {m : ℕ}

theorem update_last (L : Bool) (x : State (m + 1)) (i : Fin (m + 1)) :
    update L x i (Fin.last m) = if i = Fin.last m then !x (Fin.last m) else x (Fin.last m) := by
  split_ifs with h
  · subst h
    have hr : rightNbr x (Fin.last m) = true := by
      unfold rightNbr
      rw [dite_eq_right (by simp)]
    unfold update
    rw [Function.update_self, hr]
    simp
  · exact Function.update_of_ne (Ne.symm h) _ _

theorem listSweep_last (L : Bool) (l : List (Fin (m + 1))) (hl : l.Nodup) (x : State (m + 1)) :
    listSweep L l x (Fin.last m) = if Fin.last m ∈ l then !x (Fin.last m) else x (Fin.last m) := by
  induction l generalizing x with
  | nil => simp [listSweep]
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    change listSweep L l (update L x i) _ = _
    rw [ih h2, update_last]
    by_cases hi : i = Fin.last m
    · subst hi
      simp [h1]
    · have : Fin.last m ∈ i :: l ↔ Fin.last m ∈ l := by
        rw [List.mem_cons]
        exact ⟨fun h => h.resolve_left (Ne.symm hi), Or.inr⟩
      simp only [this, hi, ite_false]

/-- The last cell flips in every sweep. -/
theorem sweep_last (σ : Equiv.Perm (Fin (m + 1))) (L : Bool) (x : State (m + 1)) :
    sweep σ L x (Fin.last m) = !x (Fin.last m) := by
  rw [sweep_eq_listSweep, listSweep_last L _ ((List.nodup_finRange _).map σ.injective), ite_eq_left]
  exact List.mem_map.2 ⟨σ.symm (Fin.last m), List.mem_finRange _, by simp⟩

theorem bitKernel_last {p : ℝ} {σ : Equiv.Perm (Fin (m + 1))} {x y : State (m + 1)} (h : bitKernel p σ x y ≠ 0) :
    y (Fin.last m) = !x (Fin.last m) := by
  unfold bitKernel at h
  by_cases h1 : sweep σ true x = y
  · rw [← h1, sweep_last]
  · by_cases h2 : sweep σ false x = y
    · rw [← h2, sweep_last]
    · simp [h1, h2] at h

theorem bitKernel_pow_last {p : ℝ} {σ : Equiv.Perm (Fin (m + 1))} {t : ℕ} {x y : State (m + 1)}
    (h : (bitKernel p σ ^ t) x y ≠ 0) : y (Fin.last m) = xor (x (Fin.last m)) (decide (t % 2 = 1)) := by
  induction t generalizing y with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    have : x = y := by
      by_contra hc
      exact h (ite_eq_right hc)
    simp [this]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [bitKernel_last (right_ne_zero_of_mul hz), ih (left_ne_zero_of_mul hz)]
    rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
    · have : (t + 1) % 2 = 1 := by omega
      simp [h2, this]
    · have : (t + 1) % 2 = 0 := by omega
      simp [h2, this]

theorem half_kernel_pos (hm : 1 ≤ m) (x y : State (m + 1)) :
    (rateKernel (1 / 2) (1 / 2) (baseOrder m) ^ (2 * m + clock x - clock y)) x y ≠ 0 := by
  have hy := clock_le hm y
  rw [(kernel_pow hm (1 / 2) (1 / 2) _ x y).1 m (by omega)]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  have hr : (m + i.val) / m ≠ 0 := by
    have : 1 ≤ (m + i.val) / m := (Nat.one_le_div_iff (by omega)).2 (by omega)
    omega
  rw [letterKernel_pow (by norm_num), show (1 / 2 + 1 / 2 - 1 : ℝ) = 0 by norm_num, zero_pow hr, zero_mul, add_zero]
  cases word y i <;> norm_num [letterLaw]

/-- The parity of `c(h x)` and the last cell of `x` differ by a constant. -/
theorem class_iff_last (hm : 1 ≤ m) {σ : Equiv.Perm (Fin (m + 1))} {h : Equiv.Perm (State (m + 1))}
    (hh : IsRelabelling σ h) (x y : State (m + 1)) (t : ℕ) :
    clock (h y) % 2 = (clock (h x) + t) % 2 ↔ y (Fin.last m) = xor (x (Fin.last m)) (decide (t % 2 = 1)) := by
  set s := 2 * m + clock (h x) - clock (h y) with hs
  have hpos := half_kernel_pos hm (h x) (h y)
  have h1 := kernel_pow_parity hm hpos
  rw [← rateKernel_pow_relabel hh (by norm_num) (by norm_num) (by norm_num) (by norm_num), rateKernel_random] at hpos
  have h2 := bitKernel_pow_last hpos
  rw [← hs] at h1 h2
  rw [h1, h2]
  rcases Nat.mod_two_eq_zero_or_one s with a | a <;> rcases Nat.mod_two_eq_zero_or_one t with b | b
  · simp [a, b]; omega
  · simp [a, b]; omega
  · simp [a, b]; omega
  · simp [a, b]; omega

theorem arrivalLaw_eq_classLaw (hm : 1 ≤ m) {p : ℝ} (hp : p ≠ 1) {σ : Equiv.Perm (Fin (m + 1))}
    {h : Equiv.Perm (State (m + 1))} (hh : IsRelabelling σ h) (x : State (m + 1)) (t : ℕ) (y : State (m + 1)) :
    arrivalLaw p p h x t y = classLaw x t y := by
  unfold arrivalLaw classLaw
  rw [eqLaw_equal hp]
  exact ite_congr (propext (class_iff_last hm hh x y t)) (fun _ => rfl) fun _ => rfl

theorem rateWorstDist_eq_worstDist (hm : 1 ≤ m) {p : ℝ} (hp : p ≠ 1) {σ : Equiv.Perm (Fin (m + 1))}
    {h : Equiv.Perm (State (m + 1))} (hh : IsRelabelling σ h) (t : ℕ) :
    rateWorstDist p p σ h t = worstDist p σ t := by
  unfold rateWorstDist rateStartDist worstDist
  simp only [rateKernel_random, arrivalLaw_eq_classLaw hm hp hh]

/-- For random bits the distance is that of the base order, for every update order. -/
theorem worstDist_eq_baseDist (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (σ : Equiv.Perm (Fin (m + 1)))
    (t : ℕ) : worstDist p σ t = baseDist m p p t := by
  obtain ⟨h, hh⟩ := exists_relabelling σ
  rw [← rateWorstDist_eq_worstDist hm hp1.ne hh, rateWorstDist_relabel hp0 hp1.le hp0 hp1.le hh]
  rfl

end CutoffRuleCellularAutomatonDriven
