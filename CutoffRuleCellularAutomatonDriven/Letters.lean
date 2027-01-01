/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CutoffRuleCellularAutomatonDriven.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The matrix `K` on one letter

For `κ = a + b - 1 ≠ 1` the entries of `K ^ r` are `ϖ_w + κ ^ r (δ_(u,w) - ϖ_w)`. For rates `a, b ∈ [0, 1]` the powers of
`K` are stochastic, and if `|κ| < 1` they converge to the matrix with both rows `ϖ`.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

/-- The exceptional case in the equilibrium argument. -/
theorem letterKernel_one_one : letterKernel 1 1 = 1 := by
  ext u w
  cases u <;> cases w <;> simp [letterKernel]

/-- Stationarity alone cannot select the letter law at this endpoint. -/
theorem vecMul_letterKernel_one_one (v : Bool → ℝ) : Matrix.vecMul v (letterKernel 1 1) = v := by
  rw [letterKernel_one_one, Matrix.vecMul_one]

theorem letterLaw_sum {a b : ℝ} (h : a + b - 1 ≠ 1) : letterLaw a b true + letterLaw a b false = 1 := by
  have h' : 1 - (a + b - 1) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  simp only [letterLaw, ite_true, Bool.false_eq_true, ite_false]
  rw [← add_div, div_eq_one_iff_eq h']
  ring

theorem letterLaw_mul {a b : ℝ} (h : a + b - 1 ≠ 1) :
    letterLaw a b true * (1 - (a + b - 1)) = 1 - a ∧ letterLaw a b false * (1 - (a + b - 1)) = 1 - b := by
  have h' : 1 - (a + b - 1) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  simp only [letterLaw, ite_true, Bool.false_eq_true, ite_false]
  exact ⟨div_mul_cancel₀ _ h', div_mul_cancel₀ _ h'⟩

theorem letterKernel_pow {a b : ℝ} (h : a + b - 1 ≠ 1) (r : ℕ) (u w : Bool) :
    (letterKernel a b ^ r) u w =
      letterLaw a b w + (a + b - 1) ^ r * ((if u = w then 1 else 0) - letterLaw a b w) := by
  obtain ⟨h1, h2⟩ := letterLaw_mul h
  have h3 := letterLaw_sum h
  induction r generalizing u with
  | zero => rw [pow_zero, pow_zero, Matrix.one_apply]; ring
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_bool, ih, ih, pow_succ]
    generalize (a + b - 1) ^ r = c
    cases u <;> cases w <;> simp only [letterKernel, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false]
    · linear_combination (-c) * h2
    · linear_combination (-c) * h1
    · linear_combination (-c) * h2
    · linear_combination (-c) * h1

theorem letterKernel_nonneg {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (u w : Bool) :
    0 ≤ letterKernel a b u w := by
  cases u <;> cases w <;> simp [letterKernel] <;> assumption

theorem letterKernel_sum (a b : ℝ) (u : Bool) : ∑ w, letterKernel a b u w = 1 := by
  rw [Fintype.sum_bool]
  cases u <;> simp [letterKernel]

theorem letterKernel_pow_nonneg {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (r : ℕ) (u w : Bool) :
    0 ≤ (letterKernel a b ^ r) u w := by
  induction r generalizing u with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (letterKernel_nonneg ha ha1 hb hb1 _ _) (ih v)

theorem letterKernel_pow_sum (a b : ℝ) (r : ℕ) (u : Bool) : ∑ w, (letterKernel a b ^ r) u w = 1 := by
  induction r generalizing u with
  | zero => simp [Matrix.one_apply]
  | succ r ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih, mul_one]
    exact letterKernel_sum a b u

theorem kappa_ne_one {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h11 : ¬ (a = 1 ∧ b = 1)) : a + b - 1 ≠ 1 := fun h =>
  h11 ⟨by linarith, by linarith⟩

theorem abs_kappa_lt_one {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h00 : ¬ (a = 0 ∧ b = 0)) (h11 : ¬ (a = 1 ∧ b = 1)) : |a + b - 1| < 1 := by
  rw [abs_lt]
  constructor
  · by_contra h
    exact h00 ⟨by linarith, by linarith⟩
  · by_contra h
    exact h11 ⟨by linarith, by linarith⟩

theorem letterLaw_nonneg {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (w : Bool) : 0 ≤ letterLaw a b w := by
  have h : 0 ≤ 1 - (a + b - 1) := by linarith
  cases w <;> simp only [letterLaw, ite_true, Bool.false_eq_true, ite_false]
  · exact div_nonneg (by linarith) h
  · exact div_nonneg (by linarith) h

theorem letterLaw_vecMul {a b : ℝ} (h : a + b - 1 ≠ 1) :
    Matrix.vecMul (letterLaw a b) (letterKernel a b) = letterLaw a b := by
  obtain ⟨h1, h2⟩ := letterLaw_mul h
  funext w
  rw [Matrix.vecMul, dotProduct, Fintype.sum_bool]
  cases w <;> simp only [letterKernel, ite_true, Bool.false_eq_true, ite_false]
  · linear_combination (1 - b) * letterLaw_sum h - h2
  · linear_combination (1 - a) * letterLaw_sum h - h1

theorem letterKernel_charpoly (a b : ℝ) : (letterKernel a b).charpoly =
    (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (a + b - 1)) := by
  rw [← Matrix.charpoly_reindex finTwoEquiv.symm, Matrix.charpoly_fin_two]
  have e1 : (Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm (letterKernel a b)).trace = a + b := by
    simp [Matrix.trace_fin_two, letterKernel, finTwoEquiv]
  have e2 : (Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm (letterKernel a b)).det = a + b - 1 := by
    simp [Matrix.det_fin_two, letterKernel, finTwoEquiv]
    ring
  rw [e1, e2]
  simp only [Polynomial.C_sub, Polynomial.C_add, Polynomial.C_1]
  ring

theorem tendsto_letterKernel_pow {a b : ℝ} (hκ : |a + b - 1| < 1) (u w : Bool) :
    Tendsto (fun r : ℕ => (letterKernel a b ^ r) u w) atTop (𝓝 (letterLaw a b w)) := by
  have h : a + b - 1 ≠ 1 := fun hc => by rw [hc, abs_one] at hκ; exact lt_irrefl _ hκ
  simp only [letterKernel_pow h]
  have := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hκ).mul_const
    ((if u = w then 1 else 0) - letterLaw a b w)).const_add (letterLaw a b w)
  simpa using this

/-- A sum over words of a product over letters. -/
theorem sum_words {m : ℕ} (f : Fin m → Bool → ℝ) : ∑ W : Fin m → Bool, ∏ i, f i (W i) = ∏ i, ∑ w, f i w := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

end CutoffRuleCellularAutomatonDriven
