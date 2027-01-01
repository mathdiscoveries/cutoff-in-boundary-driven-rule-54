/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CutoffRuleCellularAutomatonDriven.Main

/-!
# Sanity tests

1. For each compared theorem with variables or hypotheses before its conclusion, objects that satisfy the hypotheses.
   The examples that fix the length of the row have two cells. Those that need a relabelling use `flipSecond` for the
   order `(2, 1)`.
2. A relabelling of the order `(2, 1)` of two cells, which is not the base order.
3. For each definition of `Challenge.lean`, a test that holds and a test that fails.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

namespace Sanity

/-! ## Hypotheses of the compared theorems -/

theorem cutoff_right_wall_one_nonvacuous :
    ∃ (p : ℝ) (_ : 0 < p) (_ : p < 1) (_ : p ≠ 1 / 2) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1), True :=
  ⟨1 / 3, by norm_num, by norm_num, by norm_num, 1 / 2, by norm_num, by norm_num, trivial⟩

theorem update_orders_conjugate_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : Equiv.Perm (Fin (m + 1))), True :=
  ⟨1, le_rfl, Equiv.swap 0 1, trivial⟩

/-- The path that alternates between the states `00` and `11` of two cells, for the rates `1/2` and `1/2`. -/
theorem coordinates_deterministic_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (a b : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) (_ : 0 ≤ b) (_ : b ≤ 1) (X : ℕ → State (m + 1))
      (_ : ∀ t : ℕ, 0 < rateKernel a b (baseOrder m) (X t) (X (t + 1))), True := by
  refine ⟨1, le_rfl, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    fun t => if t % 2 = 0 then ![false, false] else ![true, true], fun t => ?_, trivial⟩
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have h' : (t + 1) % 2 = 1 := by omega
    simp only [h, h', ite_true, one_ne_zero, ite_false, (rateKernel_two_values _ _).1]
    norm_num
  · have h' : (t + 1) % 2 = 0 := by omega
    simp only [h, h', ite_true, one_ne_zero, ite_false, (rateKernel_two_values _ _).2.2.2]
    norm_num

theorem coordinates_bijective_nonvacuous : ∃ (m : ℕ) (_ : 1 ≤ m), True := ⟨1, le_rfl, trivial⟩

theorem transition_formula_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (a b : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) (_ : 0 ≤ b) (_ : b ≤ 1) (_ : ℕ)
      (_ _ : State (m + 1)), True :=
  ⟨1, le_rfl, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, fun _ => false, fun _ => true,
    trivial⟩

theorem random_bit_case_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (p : ℝ) (_ : 0 ≤ p) (_ : p ≤ 1) (_ : Equiv.Perm (Fin (m + 1))), True :=
  ⟨1, le_rfl, 1 / 3, by norm_num, by norm_num, Equiv.swap 0 1, trivial⟩

theorem letter_chain_nonvacuous : ∃ (a b : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) (_ : 0 ≤ b) (_ : b ≤ 1), True :=
  ⟨1 / 2, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem step_changes_class_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (a b : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) (_ : 0 ≤ b) (_ : b ≤ 1) (x y : State (m + 1))
      (_ : rateKernel a b (baseOrder m) x y ≠ 0), True := by
  refine ⟨1, le_rfl, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ![false, false], ![true, true],
    ?_, trivial⟩
  rw [(rateKernel_two_values _ _).1]
  norm_num

theorem equilibrium_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (a b : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) (_ : 0 ≤ b) (_ : b ≤ 1) (_ : ¬ (a = 0 ∧ b = 0))
      (_ : ¬ (a = 1 ∧ b = 1)), True :=
  ⟨1, le_rfl, 1 / 2, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem equilibrium_equal_rates_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (a : ℝ) (_ : 0 ≤ a) (_ : a < 1) (_ : State (m + 1)), True :=
  ⟨1, le_rfl, 1 / 2, by norm_num, by norm_num, fun _ => false, trivial⟩

theorem distance_of_order_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (a b : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) (_ : 0 ≤ b) (_ : b ≤ 1)
      (_ : ¬ (a = 1 ∧ b = 1)) (σ : Equiv.Perm (Fin (m + 1))) (h : Equiv.Perm (State (m + 1)))
      (_ : IsRelabelling σ h) (_ : ℕ), True :=
  ⟨1, le_rfl, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by norm_num,
    Equiv.swap 0 1, flipSecond, isRelabelling_swap, 1, trivial⟩

theorem cutoff_two_rates_nonvacuous :
    ∃ (a b : ℝ) (_ : 0 ≤ a) (_ : a < 1) (_ : 0 ≤ b) (_ : b < 1) (_ : ¬ (a = 0 ∧ b = 0)) (_ : a + b ≠ 1), True :=
  ⟨1 / 2, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem random_bit_profile_nonvacuous :
    ∃ (p : ℝ) (_ : 0 < p) (_ : p < 1) (_ : p ≠ 1 / 2) (δ : ℝ) (_ : 0 < δ), True :=
  ⟨1 / 3, by norm_num, by norm_num, by norm_num, 1, one_pos, trivial⟩

theorem random_bit_profile_every_start_nonvacuous :
    ∃ (p : ℝ) (_ : 0 < p) (_ : p < 1) (_ : p ≠ 1 / 2) (δ : ℝ) (_ : 0 < δ) (m : ℕ) (_ : 1 ≤ m)
      (σ : Equiv.Perm (Fin (m + 1))) (h : Equiv.Perm (State (m + 1))) (_ : IsRelabelling σ h) (_ : State (m + 1))
      (_ : ℕ), True :=
  ⟨1 / 3, by norm_num, by norm_num, by norm_num, 1, one_pos, 1, le_rfl, Equiv.swap 0 1, flipSecond, isRelabelling_swap,
    fun _ => false, 1, trivial⟩

theorem random_bit_orders_nonvacuous : ∃ (p : ℝ) (_ : 0 < p) (_ : p < 1), True :=
  ⟨1 / 3, by norm_num, by norm_num, trivial⟩

theorem random_bit_limit_points_nonvacuous :
    ∃ (p : ℝ) (_ : 0 < p) (_ : p < 1) (_ : p ≠ 1 / 2) (_ : ℝ) (_ : (m : ℕ) → Equiv.Perm (Fin (m + 1))), True :=
  ⟨1 / 3, by norm_num, by norm_num, by norm_num, 0, fun m => baseOrder m, trivial⟩

theorem sweep_diagonalizable_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (a b : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) (_ : 0 ≤ b) (_ : b ≤ 1) (_ : a + b ≠ 1)
      (_ : Equiv.Perm (Fin (m + 1))), True :=
  ⟨1, le_rfl, 1 / 2, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Equiv.swap 0 1, trivial⟩

theorem balanced_rates_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (a b : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) (_ : 0 ≤ b) (_ : b ≤ 1) (_ : a + b = 1)
      (σ : Equiv.Perm (Fin (m + 1))) (h : Equiv.Perm (State (m + 1))) (_ : IsRelabelling σ h), True :=
  ⟨1, le_rfl, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Equiv.swap 0 1, flipSecond,
    isRelabelling_swap, trivial⟩

theorem absorbing_rate_bounds_nonvacuous :
    ∃ (κ : ℝ) (_ : 0 < κ) (_ : κ < 1) (a b : ℝ) (_ : (a = 1 ∧ b = κ) ∨ (a = κ ∧ b = 1)) (m : ℕ) (_ : 1 ≤ m), True :=
  ⟨1 / 2, by norm_num, by norm_num, 1, 1 / 2, Or.inl ⟨rfl, rfl⟩, 1, le_rfl, trivial⟩

theorem cutoff_absorbing_rate_nonvacuous :
    ∃ (κ : ℝ) (_ : 0 < κ) (_ : κ < 1) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1), True :=
  ⟨1 / 2, by norm_num, by norm_num, 1 / 2, by norm_num, by norm_num, trivial⟩

theorem rate_cases_nonvacuous : ∃ (a b : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) (_ : 0 ≤ b) (_ : b ≤ 1), True :=
  ⟨1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem comparison_inequalities_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (a b : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) (_ : 0 ≤ b) (_ : b ≤ 1) (_ : ¬ (a = 0 ∧ b = 0))
      (_ : ¬ (a = 1 ∧ b = 1)) (_ : State (m + 1)) (_ _ : ℕ), True :=
  ⟨1, le_rfl, 1 / 2, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ => false, 1, 0, trivial⟩

theorem comparison_exponential_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (a b : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1) (_ : 0 ≤ b) (_ : b ≤ 1) (_ : ¬ (a = 0 ∧ b = 0))
      (_ : ¬ (a = 1 ∧ b = 1)) (_ : State (m + 1)) (_ _ : ℕ) (h : ℝ) (_ : 1 ≤ h), True :=
  ⟨1, le_rfl, 1 / 2, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ => false, 1, 0, 1, le_rfl, trivial⟩

/-! ## The row and its sweeps -/

theorem state_card : Fintype.card (State 3) = 8 := by simp

theorem state_card_ne : Fintype.card (State 3) ≠ 7 := by simp

theorem leftNbr_first : leftNbr true ![false, false] 0 = true := by decide

theorem leftNbr_second : ¬ leftNbr true ![false, false] 1 = true := by decide

theorem rightNbr_last : rightNbr ![false, false] 1 = true := by decide

theorem rightNbr_first : ¬ rightNbr ![false, false] 0 = true := by decide

/-- With left bit `0` the first cell keeps its value if the second one is `0`. -/
theorem update_keeps : update false ![true, false] 0 = ![true, false] := by decide

theorem update_flips : update true ![true, false] 0 ≠ ![true, false] := by decide

/-- The order `(1, 2)`: first the left bit `1` flips the first cell, then the second cell flips. -/
theorem sweep_value : sweep (Equiv.refl (Fin 2)) true ![false, false] = ![true, true] := by decide

/-- The result depends on the order: in the order `(2, 1)` the left bit `0` gives `11`, in the order `(1, 2)` it does not. -/
theorem sweep_order : sweep (Equiv.swap (0 : Fin 2) 1) false ![false, false] = ![true, true] ∧
    sweep (Equiv.refl (Fin 2)) false ![false, false] = ![false, true] := by decide

theorem sweep_value_ne : sweep (Equiv.refl (Fin 2)) false ![false, false] ≠ ![true, true] := by decide

/-! ## The chain driven by random bits -/

theorem bitKernel_value : bitKernel (1 / 3) (Equiv.refl (Fin 2)) ![false, false] ![true, true] = 1 / 3 := by
  simp (decide := true) [bitKernel]

theorem bitKernel_value_ne : bitKernel (1 / 3) (Equiv.refl (Fin 2)) ![false, false] ![false, true] ≠ 1 / 3 := by
  simp (decide := true) only [bitKernel, ite_true, ite_false]
  norm_num

theorem classLaw_value : classLaw (m := 1) ![false, false] 1 ![false, true] = 1 / 2 := by
  simp (decide := true) [classLaw]

theorem classLaw_value_ne : classLaw (m := 1) ![false, false] 1 ![false, false] ≠ 1 / 2 := by
  simp (decide := true) [classLaw]

/-- Before the first sweep the distance for two cells is `1/2`. -/
theorem worstDist_start : worstDist (m := 1) (1 / 3) (Equiv.refl _) 0 = 1 / 2 := worstDist_two_zero _ _

theorem worstDist_start_ne : worstDist (m := 1) (1 / 3) (Equiv.refl _) 0 ≠ 0 := by
  rw [worstDist_start]
  norm_num

/-! ## The chain with two rates -/

theorem flipRate_first : flipRate (1 / 2) (1 / 3) ![true, false] 0 = 1 / 3 := by
  simp (decide := true) [flipRate]

theorem flipRate_first_ne : flipRate (1 / 2) (1 / 3) ![true, true] 0 ≠ 1 / 3 := by
  simp (decide := true) only [flipRate, ite_true]
  norm_num

theorem siteKernel_value : siteKernel (1 / 2) (1 / 3) 0 ![true, false] ![false, false] = 1 / 3 := by
  simp (decide := true) [siteKernel, flipRate]

theorem siteKernel_value_ne : siteKernel (1 / 2) (1 / 3) 0 ![true, false] ![true, false] ≠ 1 / 3 := by
  simp (decide := true) only [siteKernel, flipRate, ite_true, ite_false]
  norm_num

theorem rateKernel_value : rateKernel (1 / 2) (1 / 3) (baseOrder 1) ![false, false] ![true, true] = 1 / 2 :=
  (rateKernel_two_values _ _).1

theorem rateKernel_value_ne : rateKernel (1 / 2) (1 / 3) (baseOrder 1) ![true, true] ![false, false] ≠ 1 / 2 := by
  rw [(rateKernel_two_values _ _).2.2.2]
  norm_num

/-- The base order of four cells is `1, 4, 3, 2`, written `0, 3, 2, 1` with cells numbered from `0`. -/
theorem baseOrder_values :
    baseOrder 3 0 = 0 ∧ baseOrder 3 1 = 3 ∧ baseOrder 3 2 = 2 ∧ baseOrder 3 3 = 1 := by decide

theorem baseOrder_value_ne : baseOrder 3 1 ≠ 1 := by decide

/-! ## The coordinates -/

theorem secondCellZero_holds : SecondCellZero (m := 1) ![true, false] := by
  unfold SecondCellZero
  decide

theorem secondCellZero_fails : ¬ SecondCellZero (m := 1) ![false, true] := by
  unfold SecondCellZero
  decide

/-- From the state `000` of three cells the run with left bits `0` is `000, 011, 100, …`. -/
theorem zeroBitRun_values :
    zeroBitRun (m := 2) (fun _ => false) 1 = ![false, true, true] ∧
      zeroBitRun (m := 2) (fun _ => false) 2 = ![true, false, false] := by decide

theorem zeroBitRun_value_ne : zeroBitRun (m := 2) (fun _ => false) 1 ≠ ![true, false, false] := by decide

theorem visitTime_value : visitTime (zeroBitRun (m := 2) fun _ => false) 1 = 2 := visitTime_three.2

theorem visitTime_value_ne : visitTime (zeroBitRun (m := 2) fun _ => false) 1 ≠ 1 := by
  rw [visitTime_value]
  decide

theorem rho_value : rho (m := 1) ![false, true] = 1 := rho_two _

theorem rho_value_ne : rho (m := 1) ![false, false] ≠ 1 := by
  rw [rho_two]
  decide

theorem word_values : word (m := 2) (fun _ => false) 0 = false ∧ word (m := 2) (fun _ => false) 1 = true :=
  word_three

theorem word_value_ne : word (m := 2) (fun _ => false) 1 ≠ false := by
  rw [word_values.2]
  decide

/-- The state `000` has `ρ = 0` and `w = (0, 1)`, so `c = 1`. -/
theorem clock_value : clock (m := 2) (fun _ => false) = 1 := clock_three

theorem clock_value_ne : clock (m := 2) (fun _ => false) ≠ 0 := by
  rw [clock_value]
  decide

theorem letterKernel_value : letterKernel (1 / 2) (1 / 3) false false = 1 / 2 := by simp [letterKernel]

theorem letterKernel_value_ne : letterKernel (1 / 2) (1 / 3) true false ≠ 1 / 3 := by
  norm_num [letterKernel]

theorem cyclicIndex_value : cyclicIndex 2 (1 : Fin 3) = 0 := by decide

theorem cyclicIndex_value_ne : cyclicIndex 2 (1 : Fin 3) ≠ 1 := by decide

/-! ## Equilibrium and distance -/

theorem letterLaw_value : letterLaw (1 / 2) (1 / 4) true = 2 / 5 := by norm_num [letterLaw]

theorem letterLaw_value_ne : letterLaw (1 / 2) (1 / 4) false ≠ 2 / 5 := by norm_num [letterLaw]

theorem eqLaw_value : eqLaw (m := 1) (1 / 2) (1 / 2) ![false, false] = 1 / 2 := eqLaw_two_half _

theorem eqLaw_value_ne : eqLaw (m := 1) (1 / 2) (1 / 2) ![false, false] ≠ 1 := by
  rw [eqLaw_value]
  norm_num

/-- A relabelling of an order that is not the base order: flip the second of two cells. -/
theorem isRelabelling_holds : IsRelabelling (m := 1) (Equiv.swap 0 1) flipSecond := isRelabelling_swap

/-- For the order `(2, 1)` of two cells the identity is not a relabelling. -/
theorem isRelabelling_fails : ¬ IsRelabelling (m := 1) (Equiv.swap 0 1) (Equiv.refl _) := by
  intro h
  have h1 := h 0 0 le_rfl zero_le_one le_rfl zero_le_one ![false, false] ![true, true]
  rw [rateKernel_swap_value, Equiv.refl_apply, Equiv.refl_apply, (rateKernel_two_values _ _).1] at h1
  exact one_ne_zero h1

theorem arrivalLaw_value :
    arrivalLaw (m := 1) (1 / 2) (1 / 2) (Equiv.refl _) ![false, false] 1 ![false, true] = 1 / 2 := by
  rw [arrivalLaw, eqLaw_two_half, clock_two, clock_two, ite_eq_left (by decide)]

theorem arrivalLaw_value_ne :
    arrivalLaw (m := 1) (1 / 2) (1 / 2) (Equiv.refl _) ![false, false] 1 ![false, false] ≠ 1 / 2 := by
  simp only [arrivalLaw, clock_two]
  rw [ite_eq_right (by decide)]
  norm_num

theorem rateStartDist_value :
    rateStartDist (m := 1) (1 / 2) (1 / 2) (baseOrder 1) (Equiv.refl _) ![false, false] 0 = 1 / 2 :=
  rateStartDist_two_zero _ _

theorem rateStartDist_value_ne :
    rateStartDist (m := 1) (1 / 2) (1 / 2) (baseOrder 1) (Equiv.refl _) ![false, false] 0 ≠ 0 := by
  rw [rateStartDist_value]
  norm_num

theorem rateWorstDist_value :
    rateWorstDist (m := 1) (1 / 2) (1 / 2) (baseOrder 1) (Equiv.refl _) 0 = 1 / 2 := by
  rw [rateWorstDist]
  simp only [rateStartDist_two_zero]
  exact ciSup_const

theorem rateWorstDist_value_ne :
    rateWorstDist (m := 1) (1 / 2) (1 / 2) (baseOrder 1) (Equiv.refl _) 0 ≠ 0 := by
  rw [rateWorstDist_value]
  norm_num

/-! ## The word process -/

/-- From the word `01` a step leads to `10` with probability `K(0, 0)`, and never to `00`. -/
theorem wordStep_value : wordStep (1 / 2) (1 / 3) ![false, true] ![true, false] = 1 / 2 := by
  simp [wordStep, letterKernel, Fin.prod_univ_two]

theorem wordStep_value_ne : wordStep (1 / 2) (1 / 3) ![false, true] ![false, false] ≠ 1 / 2 := by
  simp [wordStep, Fin.prod_univ_two]

theorem wordLaw_value : wordLaw (1 / 2) (1 / 4) ![true, false] = 6 / 25 := by
  norm_num [wordLaw, letterLaw, Fin.prod_univ_two]

theorem wordLaw_value_ne : wordLaw (1 / 2) (1 / 4) ![true, true] ≠ 6 / 25 := by
  norm_num [wordLaw, letterLaw, Fin.prod_univ_two]

/-- The first letter is left out. -/
theorem tailSum_value : tailSum ![true, true, false] = 1 := by decide

theorem tailSum_value_ne : tailSum ![true, true, false] ≠ 2 := by decide

/-- Before the first step the word process is at its start. -/
theorem wordDistance_value : wordDistance (1 / 2) (1 / 2) 0 ![false] = 1 / 2 := by
  have h : ∀ f : (Fin 1 → Bool) → ℝ, ∑ w, f w = f ![true] + f ![false] := fun f => by
    rw [sum_cons, Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_unique]
    rfl
  rw [wordDistance, h, pow_zero, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide)]
  norm_num [wordLaw, letterLaw, abs_of_pos, abs_of_neg]

theorem wordDistance_value_ne : wordDistance (1 / 2) (1 / 2) 0 ![false] ≠ 0 := by
  rw [wordDistance_value]
  norm_num

/-! ## The functions in the profile -/

theorem erf_zero : erf 0 = 0 := by simp [erf]

theorem erf_one_ne : erf 1 ≠ 0 := erf_one_pos.ne'

/-- The exponent `2 ⌊y⌋` can be negative. -/
theorem profile_values : profile (1 / 2) (-1) = 4 ∧ profile (1 / 2) (1 / 2) = 5 / 8 := by
  have h : ⌊(1 / 2 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  have h' : Int.fract (1 / 2 : ℝ) = 1 / 2 := by rw [Int.fract, h]; norm_num
  have h1 : ⌊(-1 : ℝ)⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
  have h1' : Int.fract (-1 : ℝ) = 0 := by rw [Int.fract, h1]; norm_num
  constructor
  · rw [profile, h1, h1']; norm_num
  · rw [profile, h, h']; norm_num

theorem profile_value_ne : profile (1 / 2) (-1) ≠ 1 := by
  rw [profile_values.1]
  norm_num

/-- For `q = exp (-1)` the number `ℓ` is `1`. -/
theorem oscillation_value : oscillation (Real.exp (-1)) =
    (1 - Real.exp (-1) ^ 2) / 2 * Real.exp (2 / (1 - Real.exp (-1) ^ 2) - 1) := by
  have h : Real.log (1 / Real.exp (-1)) = 1 := by rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  rw [oscillation, h, mul_one]

theorem oscillation_value_ne : oscillation (Real.exp (-1)) ≠ 0 := by
  rw [oscillation_value]
  have h : Real.exp (-1) < 1 := Real.exp_zero ▸ Real.exp_lt_exp.2 (by norm_num)
  have h0 := Real.exp_pos (-1)
  have h1 : 0 < 1 - Real.exp (-1) ^ 2 := by nlinarith
  positivity

theorem windowTime_value : windowTime (1 / 2) 3 1 = 3 := by
  have h : ((1 : ℕ) : ℝ) * Real.log ((1 : ℕ) : ℝ) / Real.log (1 / (1 / 2)) + 3 * ((1 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by
    simp
  rw [windowTime, h, Nat.floor_natCast]

theorem windowTime_value_ne : windowTime (1 / 2) 3 1 ≠ 0 := by
  rw [windowTime_value]
  decide

/-! ## Eigenvalues and Jordan blocks -/

theorem complexKernel_value : complexKernel (1 / 2) (1 / 3) (baseOrder 1) ![true, true] ![false, false] = 1 := by
  rw [complexKernel, Matrix.map_apply, (rateKernel_two_values _ _).2.2.2, Complex.ofReal_one]

theorem complexKernel_value_ne :
    complexKernel (1 / 2) (1 / 3) (baseOrder 1) ![false, false] ![false, false] ≠ 1 := by
  rw [complexKernel, Matrix.map_apply, (rateKernel_two_values _ _).2.2.1, Complex.ofReal_zero]
  exact zero_ne_one

theorem isDiagonalizable_holds : IsDiagonalizable (Matrix.diagonal ![(1 : ℂ), 2]) :=
  ⟨1, ![1, 2], isUnit_one, by rw [mul_one, one_mul]⟩

theorem isDiagonalizable_fails : ¬ IsDiagonalizable shiftMatrix := shiftMatrix_not_diagonalizable

theorem hasJordanChain_holds : HasJordanChain shiftMatrix 0 2 := (hasJordanChain_shift_iff 2).2 (Or.inr rfl)

theorem hasJordanChain_fails : ¬ HasJordanChain shiftMatrix 0 3 := fun h => by
  have := (hasJordanChain_shift_iff 3).1 h
  omega

theorem largestJordanBlock_holds : LargestJordanBlock shiftMatrix 0 2 :=
  ⟨hasJordanChain_holds, fun j hj => by
    have := (hasJordanChain_shift_iff j).1 hj
    omega⟩

theorem largestJordanBlock_fails : ¬ LargestJordanBlock shiftMatrix 0 1 := fun h => by
  have := h.2 hasJordanChain_holds
  omega

end Sanity

end CutoffRuleCellularAutomatonDriven
