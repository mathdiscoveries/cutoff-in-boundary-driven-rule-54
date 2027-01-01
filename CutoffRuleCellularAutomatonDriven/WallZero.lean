/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Columns
public import CutoffRuleCellularAutomatonDriven.SmallCases

/-!
# The right wall 0

The rules of a run in the base order, as in `Columns`, but with the value `0` beyond the last cell. For a row of
`m + 1 ≥ 2` cells and a visit `t`, the first cell at the `m`-th visit after `t` is now the value `v` of the first cell after
the sweep at time `t`, not `1 - v`. So the time from one visit to the next is one plus the sum of two letters. For two cells an
example shows that the time of the second return is not a function of the start and of the state at that return.

The second part is about the chain with rates `a, b ∈ [0, 1]` and right wall `0`. If `a < 1`, then for every row of
`m + 1` cells, every update order and every integer function `c` of the states, some entry `P^t(x, y)` is not `0` although
no natural number `J` satisfies `t + c(y) = 2 J + c(x)`. So the exact formula for the transition probabilities with right
wall `1`, which gives `0` for such entries, does not carry over with any function in the place of `c`.
-/

@[expose] public section

namespace CutoffRuleCellularAutomatonDriven

/-- `X t i` is the bit of cell `i` after `t` sweeps in the base order, for a row of the cells `0, …, m` with right wall
`0`. All cells beyond the wall are given the value `0`. The other rules are those of `IsRun`. -/
structure IsRunZero (m : ℕ) (X : ℕ → ℕ → Bool) : Prop where
  wall : ∀ t i, m < i → X t i = false
  first : ∀ t, X t 1 = true → X (t + 1) 0 = !X t 0
  second : ∀ t, X (t + 1) 1 = xor (X t 1) (X (t + 1) 0 || X (t + 1) 2)
  rest : ∀ t i, 2 ≤ i → i ≤ m → X (t + 1) i = xor (X t i) (X t (i - 1) || X (t + 1) (i + 1))

variable {m : ℕ} {X : ℕ → ℕ → Bool}

theorem IsRunZero.inner (h : IsRunZero (m + 1) X) (hm : 1 ≤ m) : IsRunZero m (innerRow X) where
  wall t i hi := by
    unfold innerRow
    rw [ite_eq_right (by omega)]
    exact h.wall _ _ (by omega)
  first t ht := by
    simp only [innerRow, ite_true, one_ne_zero, ite_false] at ht ⊢
    rw [h.second, ht]
    simp
  second t := by
    simp only [innerRow, ite_true, one_ne_zero, ite_false, OfNat.ofNat_ne_zero]
    exact h.rest (t + 1) 2 le_rfl (by omega)
  rest t i hi him := by
    have h1 : i ≠ 0 := by omega
    have h2 : i - 1 ≠ 0 := by omega
    have h3 : i - 1 + 1 = i + 1 - 1 := by omega
    simp only [innerRow, h1, h2, ite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [h.rest (t + 1) (i + 1) (by omega) (by omega), h3]

theorem IsRunZero.macro (h : IsRunZero (m + 1) X) (hm : 1 ≤ m) {t : ℕ} (ht : X t 1 = false) :
    X (nxt X t) 1 = false ∧ nxt X t = t + 1 + (X (t + 1) 0).toNat + (X (nxt X t) 0).toNat ∧
      innerRow X (innerVisit X t) 1 = false ∧ X (innerVisit X t + 1) 1 = X (t + 1) 0 ∧
      X (nxt X t) 0 = X (innerVisit X t) 1 ∧ (X (innerVisit X t) 1 = !decide (innerVisit X t = t)) ∧
      nxt (innerRow X) (innerVisit X t) = innerVisit X (nxt X t) :=
  macro_step (p := fun t => X t 0) (q := fun t => X t 1) (r := fun t => X (t + 1) 2) h.first h.second
    (fun t ht => by
      have := h.rest (t + 1) 2 le_rfl (by omega)
      simp only [Nat.add_one_sub_one] at this
      rw [this, ht]
      simp) t ht

theorem IsRunZero.macro_two (h : IsRunZero 1 X) {t : ℕ} (ht : X t 1 = false) :
    X (nxt X t) 1 = false ∧ nxt X t = t + 1 + (X (t + 1) 0).toNat + (X (nxt X t) 0).toNat ∧
      X (nxt X t) 0 = X (t + 1) 0 := by
  have w := fun t => h.wall t 2 (by omega)
  have b0 := h.second t
  have b1 := h.second (t + 1)
  have b2 := h.second (t + 2)
  have a1 := h.first (t + 1)
  have a2 := h.first (t + 2)
  simp only [add_assoc, Nat.reduceAdd, w, Bool.or_false] at b0 b1 b2 a1 a2
  rw [ht] at b0
  unfold nxt
  cases hv : X (t + 1) 0 <;> simp_all

theorem IsRunZero.visit_nxt (hm : 1 ≤ m) (h : IsRunZero m X) {t : ℕ} (ht : X t 1 = false) :
    X (nxt X t) 1 = false ∧ nxt X t = t + 1 + (X (t + 1) 0).toNat + (X (nxt X t) 0).toNat := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨(h.macro_two ht).1, (h.macro_two ht).2.1⟩
  · exact ⟨(h.macro hk ht).1, (h.macro hk ht).2.1⟩

theorem IsRunZero.visit_iterate (hm : 1 ≤ m) (h : IsRunZero m X) {t : ℕ} (ht : X t 1 = false) (j : ℕ) :
    X ((nxt X)^[j] t) 1 = false := by
  induction j with
  | zero => exact ht
  | succ j ih => rw [Function.iterate_succ_apply']; exact (h.visit_nxt hm ih).1

theorem IsRunZero.innerVisit_iterate (h : IsRunZero (m + 1) X) (hm : 1 ≤ m) {t : ℕ} (ht : X t 1 = false) (j : ℕ) :
    innerVisit X ((nxt X)^[j] t) = (nxt (innerRow X))^[j] (innerVisit X t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact (h.macro hm (h.visit_iterate (by omega) ht j)).2.2.2.2.2.2.symm

/-- With right wall `0` formula (1) becomes `u_(j+m) = v_j`. -/
theorem IsRunZero.shift_rule (hm : 1 ≤ m) (h : IsRunZero m X) {t : ℕ} (ht : X t 1 = false) :
    X ((nxt X)^[m] t) 0 = X (t + 1) 0 := by
  induction m, hm using Nat.le_induction generalizing X t with
  | base => exact (h.macro_two ht).2.2
  | succ m hm ih =>
    obtain ⟨-, -, h3, h4, -, -, -⟩ := h.macro hm ht
    rw [Function.iterate_succ_apply', (h.macro hm (h.visit_iterate (by omega) ht m)).2.2.2.2.1,
      h.innerVisit_iterate hm ht]
    have := ih (h.inner hm) h3
    rw [← h4]
    exact this

/-- With right wall `0` the time to the next visit is one plus the letter there plus the letter at the `m`-th visit from
now. -/
theorem IsRunZero.return_time (hm : 1 ≤ m) (h : IsRunZero m X) {t : ℕ} (ht : X t 1 = false) :
    nxt X t = t + 1 + (X (nxt X t) 0).toNat + (X ((nxt X)^[m] t) 0).toNat := by
  have := (h.visit_nxt hm ht).2
  rw [h.shift_rule hm ht]
  omega

/-- The run of two cells with right wall `0` that stays in the state `00`. -/
def quietRun (_ _ : ℕ) : Bool := false

/-- The run `00, 11, 01, 10, 00, 00, …` of two cells with right wall `0`. -/
def busyRun (t i : ℕ) : Bool := (i == 0 && (t == 1 || t == 3)) || (i == 1 && (t == 1 || t == 2))

theorem quietRun_isRun : IsRunZero 1 quietRun where
  wall _ _ _ := rfl
  first _ h := by simp [quietRun] at h
  second _ := rfl
  rest _ _ h h' := by omega

theorem busyRun_isRun : IsRunZero 1 busyRun where
  wall t i hi := by
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [busyRun, h0, h1]
  first t h := by
    have : t = 1 ∨ t = 2 := by simpa [busyRun] using h
    rcases this with rfl | rfl <;> decide
  second t := by
    by_cases h : t < 4
    · interval_cases t <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 4 := ⟨t - 4, by omega⟩
      simp [busyRun]
  rest _ _ h h' := by omega

/-- With right wall `0` there are two runs of two cells that start in the same visit and are in the same state at their
second return, but at different times. So no formula like (4) can hold. -/
theorem right_wall_zero_times : ∃ X Y : ℕ → ℕ → Bool, IsRunZero 1 X ∧ IsRunZero 1 Y ∧ X 0 1 = false ∧
    (∀ i, X 0 i = Y 0 i) ∧ (∀ i, X ((nxt X)^[2] 0) i = Y ((nxt Y)^[2] 0) i) ∧ (nxt X)^[2] 0 ≠ (nxt Y)^[2] 0 := by
  have e1 : (nxt quietRun)^[2] 0 = 2 := by decide
  have e2 : (nxt busyRun)^[2] 0 = 4 := by decide
  refine ⟨quietRun, busyRun, quietRun_isRun, busyRun_isRun, rfl, fun i => by simp [quietRun, busyRun], fun i => ?_, ?_⟩
  · rw [e1, e2]; simp [quietRun, busyRun]
  · rw [e1, e2]; decide

/-! ## The transition probabilities -/

/-- The right neighbour of cell `i` when the right wall is fixed at `0`. -/
def rightNbrZero {n : ℕ} (x : State n) (i : Fin n) : Bool :=
  if h : i.val + 1 < n then x ⟨i.val + 1, h⟩ else false

/-- The probability that the update of cell `i` flips it, in the state `x`, for the right wall `0`. This is `flipRate`
with `rightNbrZero` in the place of `rightNbr`. -/
noncomputable def flipRateZero {n : ℕ} (a b : ℝ) (x : State n) (i : Fin n) : ℝ :=
  if i.val = 0 then (if rightNbrZero x i then 1 else if x i then b else a)
  else if leftNbr false x i || rightNbrZero x i then 1 else 0

/-- The transition matrix of the update of cell `i` for the right wall `0`: the cell flips with probability
`flipRateZero a b x i`, and otherwise the state does not change. -/
noncomputable def siteKernelZero {n : ℕ} (a b : ℝ) (i : Fin n) : Matrix (State n) (State n) ℝ := fun x y =>
  (if Function.update x i (!x i) = y then flipRateZero a b x i else 0) +
    (if x = y then 1 - flipRateZero a b x i else 0)

/-- The transition matrix of one sweep in the order `σ 0, σ 1, …` for the right wall `0`. In the product the left factor
acts first. -/
noncomputable def rateKernelZero {n : ℕ} (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Matrix (State n) (State n) ℝ :=
  ((List.finRange n).map fun k => siteKernelZero a b (σ k)).prod

/-- Four entries of the matrix for two cells in the base order, as a check of the definitions. -/
theorem rateKernelZero_two_values (a b : ℝ) :
    rateKernelZero a b (baseOrder 1) ![false, false] ![false, false] = 1 - a ∧
    rateKernelZero a b (baseOrder 1) ![false, false] ![true, true] = a ∧
    rateKernelZero a b (baseOrder 1) ![true, true] ![false, true] = 1 ∧
    rateKernelZero a b (baseOrder 1) ![false, true] ![true, false] = 1 := by
  have h0 : baseOrder 1 0 = 0 := by decide
  have h1 : baseOrder 1 1 = 1 := by decide
  have h : List.finRange (1 + 1) = [0, 1] := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [rateKernelZero, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Matrix.mul_apply]
    rw [sum_state_two, h0, h1]
    simp (decide := true) [siteKernelZero, flipRateZero]

theorem siteKernelZero_nonneg {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (i : Fin n)
    (x y : State n) : 0 ≤ siteKernelZero a b i x y := by
  have h : 0 ≤ flipRateZero a b x i ∧ flipRateZero a b x i ≤ 1 := by
    unfold flipRateZero
    split_ifs <;> constructor <;> first | assumption | norm_num
  unfold siteKernelZero
  refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith [h.1, h.2]

/-- The part of `rateKernelZero_quiet` that concerns a single update. -/
theorem siteKernelZero_quiet {n : ℕ} {a : ℝ} (b : ℝ) (ha1 : a < 1) (i : Fin n) :
    0 < siteKernelZero a b i (fun _ => false) fun _ => false := by
  have hne : Function.update (fun _ : Fin n => false) i true ≠ fun _ => false := fun h => by
    simpa using congrFun h i
  by_cases hi : i.val = 0 <;> simp [siteKernelZero, flipRateZero, rightNbrZero, leftNbr, hne, hi, ha1]

/-- The step from the single updates to a whole sweep in `rateKernelZero_quiet`. -/
theorem prod_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι) (l : List (Matrix ι ι ℝ))
    (h0 : ∀ A ∈ l, ∀ x y, 0 ≤ A x y) (hz : ∀ A ∈ l, 0 < A z z) : (∀ x y, 0 ≤ l.prod x y) ∧ 0 < l.prod z z := by
  induction l with
  | nil =>
    refine ⟨fun x y => ?_, by simp⟩
    rw [List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons A l ih =>
    obtain ⟨i1, i2⟩ := ih (fun B hB => h0 B (List.mem_cons_of_mem _ hB)) fun B hB => hz B (List.mem_cons_of_mem _ hB)
    have hA := h0 A List.mem_cons_self
    simp only [List.prod_cons, Matrix.mul_apply]
    refine ⟨fun x y => Finset.sum_nonneg fun w _ => mul_nonneg (hA x w) (i1 w y), ?_⟩
    exact lt_of_lt_of_le (mul_pos (hz A List.mem_cons_self) i2)
      (Finset.single_le_sum (f := fun w => A z w * l.prod w z) (fun w _ => mul_nonneg (hA z w) (i1 w z))
        (Finset.mem_univ z))

theorem rateKernelZero_quiet {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (σ : Equiv.Perm (Fin n)) : 0 < rateKernelZero a b σ (fun _ => false) fun _ => false := by
  refine (prod_diag_pos _ _ (fun A hA => ?_) fun A hA => ?_).2 <;> obtain ⟨k, -, rfl⟩ := List.mem_map.1 hA
  · exact siteKernelZero_nonneg ha ha1.le hb hb1 _
  · exact siteKernelZero_quiet b ha1 _

/-- With right wall `0` the formula for the transition probabilities does not extend. Let `a, b ∈ [0, 1]` and `a < 1`. For
every row of `m + 1` cells, every update order and every integer function `c` of the states, it is false that `P^t(x, y)`
is `0` whenever no natural number `J` satisfies `t + c(y) = 2 J + c(x)`. The proof uses one sweep that starts and ends in
the state with all cells `0`. -/
theorem right_wall_zero_transition (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (σ : Equiv.Perm (Fin (m + 1))) (c : State (m + 1) → ℤ) :
    ¬ ∀ (t : ℕ) (x y : State (m + 1)), (∀ J : ℕ, (t : ℤ) + c y ≠ 2 * J + c x) → (rateKernelZero a b σ ^ t) x y = 0 := by
  intro h
  have h1 := h 1 (fun _ => false) (fun _ => false) fun J => by omega
  rw [pow_one] at h1
  exact (rateKernelZero_quiet ha ha1 hb hb1 σ).ne' h1

end CutoffRuleCellularAutomatonDriven
