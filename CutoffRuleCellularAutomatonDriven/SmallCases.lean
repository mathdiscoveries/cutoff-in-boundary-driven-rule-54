/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CutoffRuleCellularAutomatonDriven.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Rows of two and three cells

Explicit values for the row of two cells (states `00`, `01`, `10`, `11`) and for one state of the row of three cells, a
relabelling of the order `(2, 1)` of two cells, and a `2 × 2` matrix with a Jordan block of size `2`. The tests in
`Sanity.lean` use them.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

theorem sum_state_two (f : State (1 + 1) → ℝ) :
    ∑ x, f x = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  have h : (Finset.univ : Finset (State (1 + 1))) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

theorem rateKernel_two (a b : ℝ) (σ : Equiv.Perm (Fin (1 + 1))) (x y : State (1 + 1)) :
    rateKernel a b σ x y = ∑ z, siteKernel a b (σ 0) x z * siteKernel a b (σ 1) z y := by
  have h : List.finRange (1 + 1) = [0, 1] := by decide
  simp only [rateKernel, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Matrix.mul_apply]

theorem state_two_cases (x : State (1 + 1)) :
    x = ![false, false] ∨ x = ![false, true] ∨ x = ![true, false] ∨ x = ![true, true] := by
  revert x; decide

theorem visitTime_eq {m : ℕ} (X : ℕ → State (m + 1)) (t i : ℕ) (h : SecondCellZero (X t))
    (hc : ((List.range t).filter fun s => !rightNbr (X s) 0).length = i) : visitTime X i = t := by
  classical
  have e : Nat.count (fun s => SecondCellZero (X s)) t = i := by
    rw [Nat.count_eq_card_filter_range, ← hc, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext s
    rw [Finset.mem_filter]
    simp [SecondCellZero]
  rw [← e]
  exact Nat.nth_count (p := fun s => SecondCellZero (X s)) h

theorem rho_two (x : State (1 + 1)) : rho x = (x 1).toNat := by
  rcases state_two_cases x with rfl | rfl | rfl | rfl
  · exact visitTime_eq _ 0 0 (by unfold SecondCellZero; decide) (by decide)
  · exact visitTime_eq _ 1 0 (by unfold SecondCellZero; decide) (by decide)
  · exact visitTime_eq _ 0 0 (by unfold SecondCellZero; decide) (by decide)
  · exact visitTime_eq _ 1 0 (by unfold SecondCellZero; decide) (by decide)

theorem clock_two (x : State (1 + 1)) : clock x = (x 1).toNat := by
  simp [clock, rho_two]


theorem rateKernel_two_values (a b : ℝ) :
    rateKernel a b (baseOrder 1) ![false, false] ![true, true] = a ∧
    rateKernel a b (baseOrder 1) ![false, false] ![false, true] = 1 - a ∧
    rateKernel a b (baseOrder 1) ![false, false] ![false, false] = 0 ∧
    rateKernel a b (baseOrder 1) ![true, true] ![false, false] = 1 := by
  have h0 : baseOrder 1 0 = 0 := by decide
  have h1 : baseOrder 1 1 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [rateKernel_two, sum_state_two, h0, h1]
    simp (decide := true) [siteKernel, flipRate]

theorem rateKernel_swap_value (a b : ℝ) :
    rateKernel a b (Equiv.swap (0 : Fin (1 + 1)) 1) ![false, false] ![true, true] = 1 := by
  have h0 : Equiv.swap (0 : Fin (1 + 1)) 1 0 = 1 := by decide
  have h1 : Equiv.swap (0 : Fin (1 + 1)) 1 1 = 0 := by decide
  rw [rateKernel_two, sum_state_two, h0, h1]
  simp (decide := true) [siteKernel, flipRate]

/-- The bijection that flips the second of two cells. -/
def flipSecond : Equiv.Perm (State (1 + 1)) where
  toFun x := ![x 0, !x 1]
  invFun x := ![x 0, !x 1]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem isRelabelling_swap : IsRelabelling (m := 1) (Equiv.swap 0 1) flipSecond := by
  intro a b _ _ _ _ x y
  have h0 : Equiv.swap (0 : Fin (1 + 1)) 1 0 = 1 := by decide
  have h1 : Equiv.swap (0 : Fin (1 + 1)) 1 1 = 0 := by decide
  have g0 : baseOrder 1 0 = 0 := by decide
  have g1 : baseOrder 1 1 = 1 := by decide
  rw [rateKernel_two, rateKernel_two, sum_state_two, sum_state_two, h0, h1, g0, g1]
  rcases state_two_cases x with rfl | rfl | rfl | rfl <;>
    rcases state_two_cases y with rfl | rfl | rfl | rfl <;>
      simp (decide := true) [siteKernel, flipRate]

theorem isRelabelling_base (m : ℕ) : IsRelabelling (baseOrder m) (Equiv.refl _) := fun _ _ _ _ _ _ _ _ => rfl

theorem eqLaw_two_half (y : State (1 + 1)) : eqLaw (1 / 2) (1 / 2) y = 1 / 2 := by
  cases h : word y 0 <;> norm_num [eqLaw, letterLaw, h]

theorem rateStartDist_two_zero (x : State (1 + 1)) (σ : Equiv.Perm (Fin (1 + 1))) :
    rateStartDist (1 / 2) (1 / 2) σ (Equiv.refl _) x 0 = 1 / 2 := by
  rw [rateStartDist, sum_state_two]
  simp only [arrivalLaw, eqLaw_two_half, clock_two, Equiv.refl_apply, pow_zero, Matrix.one_apply]
  rcases state_two_cases x with rfl | rfl | rfl | rfl <;> simp (decide := true) <;> norm_num

theorem worstDist_two_zero (p : ℝ) (σ : Equiv.Perm (Fin (1 + 1))) : worstDist p σ 0 = 1 / 2 := by
  have h : ∀ x : State (1 + 1), (1 / 2 : ℝ) * ∑ y, |(bitKernel p σ ^ 0) x y - classLaw x 0 y| = 1 / 2 := by
    intro x
    rw [sum_state_two]
    simp only [classLaw, pow_zero, Matrix.one_apply]
    rcases state_two_cases x with rfl | rfl | rfl | rfl <;> simp (decide := true) <;> norm_num
  rw [worstDist]
  simp only [h]
  exact ciSup_const

theorem visitTime_three : visitTime (zeroBitRun (m := 2) fun _ => false) 0 = 0 ∧
    visitTime (zeroBitRun (m := 2) fun _ => false) 1 = 2 :=
  ⟨visitTime_eq _ 0 0 (by unfold SecondCellZero; decide) (by decide),
    visitTime_eq _ 2 1 (by unfold SecondCellZero; decide) (by decide)⟩

theorem word_three : word (m := 2) (fun _ => false) 0 = false ∧ word (m := 2) (fun _ => false) 1 = true := by
  constructor
  · change zeroBitRun (m := 2) _ (visitTime (zeroBitRun (m := 2) fun _ => false) 0) 0 = false
    rw [visitTime_three.1]
    decide
  · change zeroBitRun (m := 2) _ (visitTime (zeroBitRun (m := 2) fun _ => false) 1) 0 = true
    rw [visitTime_three.2]
    decide

theorem clock_three : clock (m := 2) (fun _ => false) = 1 := by
  have h : rho (m := 2) (fun _ => false) = 0 := visitTime_three.1
  rw [clock, h, Fin.sum_univ_two, word_three.2]
  simp

/-- The matrix with rows `(0, 1)` and `(0, 0)`, a single Jordan block of size `2` at `0`. -/
def shiftMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem shiftMatrix_sq : shiftMatrix ^ 2 = 0 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shiftMatrix]

theorem shiftMatrix_ne_zero : shiftMatrix ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [shiftMatrix] at this

theorem hasJordanChain_shift_iff (k : ℕ) : HasJordanChain shiftMatrix 0 k ↔ k = 1 ∨ k = 2 := by
  have hz : shiftMatrix - (0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = shiftMatrix := by simp
  unfold HasJordanChain
  rw [hz]
  constructor
  · rintro ⟨v, h1, h2⟩
    by_contra hk
    have hk' : k = 0 ∨ 3 ≤ k := by omega
    rcases hk' with rfl | hk'
    · exact h2 h1
    · apply h2
      rw [show k - 1 = 2 + (k - 3) by omega, pow_add, shiftMatrix_sq, zero_mul, Matrix.zero_mulVec]
  · rintro (rfl | rfl)
    · refine ⟨![1, 0], ?_, ?_⟩
      · rw [pow_one]
        ext i
        fin_cases i <;> simp [shiftMatrix]
      · intro h
        have := congrFun h 0
        simp at this
    · refine ⟨![0, 1], ?_, ?_⟩
      · rw [shiftMatrix_sq, Matrix.zero_mulVec]
      · intro h
        have := congrFun h 0
        simp [shiftMatrix] at this

theorem shiftMatrix_not_diagonalizable : ¬ IsDiagonalizable shiftMatrix := by
  rintro ⟨S, d, hS, h⟩
  have h2 : S * (Matrix.diagonal d * Matrix.diagonal d) = 0 := by
    rw [← mul_assoc, ← h, mul_assoc, ← h, ← mul_assoc, ← pow_two, shiftMatrix_sq, zero_mul]
  have h3 : Matrix.diagonal d * Matrix.diagonal d = 0 := (hS.mul_right_eq_zero).1 h2
  have h4 : d = 0 := by
    ext i
    have := congrFun (congrFun h3 i) i
    simpa using this
  rw [h4] at h
  have h5 : shiftMatrix * S = 0 := by rw [h]; simp
  exact shiftMatrix_ne_zero ((hS.mul_left_eq_zero).1 h5)

theorem erf_one_pos : 0 < erf 1 := by
  unfold erf
  refine mul_pos (by positivity) ?_
  exact intervalIntegral.intervalIntegral_pos_of_pos (by apply Continuous.intervalIntegrable; fun_prop)
    (fun x => Real.exp_pos _) one_pos

end CutoffRuleCellularAutomatonDriven
