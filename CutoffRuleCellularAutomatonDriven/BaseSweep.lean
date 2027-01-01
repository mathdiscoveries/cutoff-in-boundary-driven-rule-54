/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CutoffRuleCellularAutomatonDriven.Columns
public import CutoffRuleCellularAutomatonDriven.Steps

/-!
# The sweep in the base order

One sweep in the base order is described cell by cell. So the successive states of a row of at least two cells form a run
in the sense of `IsRun`. For all rates, one step of the chain in the base order is the sweep that leaves a prescribed bit
`v` in the first cell. If the second cell is `0`, the bit `v` has probability `K(x_1, 1 - v)`. If the second cell is `1`,
the first cell flips.
-/

@[expose] public section

namespace CutoffRuleCellularAutomatonDriven

/-- The cells of a state as a function on the natural numbers, with the value `1` beyond the last cell. -/
def cell {m : ℕ} (x : State (m + 1)) (i : ℕ) : Bool := if h : i < m + 1 then x ⟨i, h⟩ else true

theorem cell_val {m : ℕ} (x : State (m + 1)) (i : Fin (m + 1)) : cell x i.val = x i := by
  unfold cell
  rw [dite_eq_left i.isLt]

theorem cell_zero {m : ℕ} (x : State (m + 1)) : cell x 0 = x 0 := cell_val x 0

theorem cell_injective {m : ℕ} {x y : State (m + 1)} (h : ∀ i, cell x i = cell y i) : x = y :=
  funext fun i => by rw [← cell_val x, ← cell_val y, h]

theorem rightNbr_eq_cell {m : ℕ} (x : State (m + 1)) (i : Fin (m + 1)) : rightNbr x i = cell x (i.val + 1) := rfl

theorem leftNbr_eq_cell {m : ℕ} (L : Bool) (x : State (m + 1)) (i : Fin (m + 1)) (hi : i.val ≠ 0) :
    leftNbr L x i = cell x (i.val - 1) := by
  have h : i.val - 1 < m + 1 := by omega
  simp only [leftNbr, ite_eq_right hi, cell, h, dite_true]

theorem secondCellZero_iff {m : ℕ} (x : State (m + 1)) : SecondCellZero x ↔ cell x 1 = false := Iff.rfl

/-- Updates of cells in decreasing order: each update reads the old left neighbour and the new right neighbour. -/
theorem listSweep_decreasing {n : ℕ} (L : Bool) (l : List (Fin n)) (hl : l.Pairwise (· > ·)) (x : State n)
    (i : Fin n) : (i ∈ l → listSweep L l x i = xor (x i) (leftNbr L x i || rightNbr (listSweep L l x) i)) ∧
      (i ∉ l → listSweep L l x i = x i) := by
  induction l generalizing x i with
  | nil => simp [listSweep]
  | cons j l ih =>
    obtain ⟨hj, hl'⟩ := List.pairwise_cons.1 hl
    have hz : listSweep L (j :: l) x = listSweep L l (update L x j) := rfl
    have hne : ∀ k : Fin n, k ≠ j → update L x j k = x k := fun k hk => Function.update_of_ne hk _ _
    rw [hz]
    constructor
    · intro hi
      by_cases hij : i = j
      · subst hij
        have hil : i ∉ l := fun hc => lt_irrefl _ (hj i hc)
        rw [(ih hl' _ i).2 hil]
        have hr : rightNbr (listSweep L l (update L x i)) i = rightNbr x i := by
          unfold rightNbr
          split_ifs with hs
          · have h1 : (⟨i.val + 1, hs⟩ : Fin n) ∉ l := fun hc => by
              have := Fin.lt_def.1 (hj _ hc)
              simp at this
            rw [(ih hl' _ _).2 h1, hne _ (by intro he; have := congrArg Fin.val he; simp at this)]
          · rfl
        rw [hr]
        exact Function.update_self _ _ _
      · have hil : i ∈ l := by
          rcases List.mem_cons.1 hi with h | h
          · exact absurd h hij
          · exact h
        have hlt := Fin.lt_def.1 (hj i hil)
        rw [(ih hl' _ i).1 hil, hne i hij]
        congr 2
        unfold leftNbr
        split_ifs with h0
        · rfl
        · exact hne _ (by intro he; have := congrArg Fin.val he; simp only at this; omega)
    · intro hi
      rw [(ih hl' _ i).2 fun hc => hi (by simp [hc]), hne i fun hc => hi (by simp [hc])]

theorem baseOrder_zero (m : ℕ) : baseOrder m 0 = 0 := by
  simp only [baseOrder, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_zero, finRotate_last]

theorem baseOrder_succ (m : ℕ) (k : Fin m) : (baseOrder m k.succ).val = m - k.val := by
  have h : Fin.rev k.succ ≠ Fin.last m := by
    intro hc
    have := congrArg Fin.val hc
    simp only [Fin.val_rev, Fin.val_succ, Fin.val_last] at this
    omega
  simp only [baseOrder, Equiv.trans_apply, Fin.revPerm_apply]
  rw [coe_finRotate_of_ne_last h]
  simp only [Fin.val_rev, Fin.val_succ]
  omega

/-- The cells `n, n - 1, …, 2` in this order: the base order without the first cell. -/
def tailCells (m : ℕ) : List (Fin (m + 1)) := (List.finRange m).map fun k => baseOrder m k.succ

theorem baseList (m : ℕ) : (List.finRange (m + 1)).map (baseOrder m) = 0 :: tailCells m := by
  rw [List.finRange_succ, List.map_cons, baseOrder_zero, List.map_map]
  rfl

theorem tailCells_pairwise (m : ℕ) : (tailCells m).Pairwise (· > ·) := by
  unfold tailCells
  rw [List.pairwise_map]
  refine (List.pairwise_lt_finRange m).imp fun {i j} hij => ?_
  rw [gt_iff_lt, Fin.lt_def, baseOrder_succ, baseOrder_succ]
  have := Fin.lt_def.1 hij
  omega

theorem mem_tailCells {m : ℕ} (i : Fin (m + 1)) : i ∈ tailCells m ↔ i.val ≠ 0 := by
  unfold tailCells
  rw [List.mem_map]
  constructor
  · rintro ⟨k, -, rfl⟩
    rw [baseOrder_succ]
    omega
  · intro hi
    refine ⟨⟨m - i.val, by omega⟩, List.mem_finRange _, Fin.ext ?_⟩
    rw [baseOrder_succ]
    simp only
    omega

/-- The updates of the cells `n, n - 1, …, 2`. -/
def tailSweep {m : ℕ} (x : State (m + 1)) : State (m + 1) := listSweep false (tailCells m) x

theorem listSweep_bit {n : ℕ} (L : Bool) (l : List (Fin n)) (hl : ∀ i ∈ l, i.val ≠ 0) (x : State n) :
    listSweep L l x = listSweep false l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change listSweep L l (update L x i) = listSweep false l (update false x i)
    have : update L x i = update false x i := by
      have h0 := hl i (by simp)
      unfold update leftNbr
      rw [ite_eq_right h0, ite_eq_right h0]
    rw [ih fun j hj => hl j (by simp [hj]), this]

theorem sweep_base {m : ℕ} (L : Bool) (x : State (m + 1)) :
    sweep (baseOrder m) L x = tailSweep (if (L || cell x 1) then flipCell 0 x else x) := by
  rw [sweep_eq_listSweep, baseList]
  change listSweep L (tailCells m) (update L x 0) = _
  rw [listSweep_bit L _ fun i hi => (mem_tailCells i).1 hi, update_first L x 0 rfl]
  rfl

theorem tailSweep_zero {m : ℕ} (x : State (m + 1)) : cell (tailSweep x) 0 = cell x 0 := by
  rw [cell_zero, cell_zero]
  exact (listSweep_decreasing false _ (tailCells_pairwise m) x 0).2 fun h => (mem_tailCells _).1 h rfl

theorem tailSweep_cell {m : ℕ} (x : State (m + 1)) (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) :
    cell (tailSweep x) i = xor (cell x i) (cell x (i - 1) || cell (tailSweep x) (i + 1)) := by
  have h := (listSweep_decreasing false _ (tailCells_pairwise m) x ⟨i, by omega⟩).1
    ((mem_tailCells _).2 (by simp only; omega))
  rw [leftNbr_eq_cell _ _ _ (by simp only; omega), ← cell_val (listSweep _ _ _), ← cell_val x] at h
  exact h

theorem cell_flipCell_ne {m : ℕ} (x : State (m + 1)) (i : ℕ) (hi : i ≠ 0) : cell (flipCell 0 x) i = cell x i := by
  unfold cell
  split_ifs
  · exact Function.update_of_ne (by intro hc; exact hi (congrArg Fin.val hc)) _ _
  · rfl

theorem cell_flipCell_zero {m : ℕ} (x : State (m + 1)) : cell (flipCell 0 x) 0 = !cell x 0 := by
  rw [cell_zero, cell_zero]
  exact Function.update_self _ _ _

/-- The states of `X` are linked by sweeps in the base order, each with a left bit of its own. -/
def IsPath {m : ℕ} (X : ℕ → State (m + 1)) : Prop := ∀ t, ∃ L, X (t + 1) = sweep (baseOrder m) L (X t)

theorem sweep_base_zero {m : ℕ} (L : Bool) (x : State (m + 1)) :
    cell (sweep (baseOrder m) L x) 0 = xor (cell x 0) (L || cell x 1) := by
  rw [sweep_base, tailSweep_zero]
  cases (L || cell x 1)
  · simp
  · simp [cell_flipCell_zero]

theorem IsPath.isRun {m : ℕ} (hm : 1 ≤ m) {X : ℕ → State (m + 1)} (h : IsPath X) :
    IsRun m fun t => cell (X t) where
  wall t i hi := by
    unfold cell
    rw [dite_eq_right_iff]
    intro hc
    omega
  first t ht := by
    obtain ⟨L, hL⟩ := h t
    change cell (X t) 1 = true at ht
    rw [hL, sweep_base_zero, ht]
    simp
  second t := by
    obtain ⟨L, hL⟩ := h t
    rw [hL, sweep_base, tailSweep_cell _ 1 le_rfl hm, tailSweep_zero]
    split_ifs
    · rw [cell_flipCell_ne _ _ one_ne_zero]
    · rfl
  rest t i hi him := by
    obtain ⟨L, hL⟩ := h t
    rw [hL, sweep_base, tailSweep_cell _ i (by omega) him]
    split_ifs
    · rw [cell_flipCell_ne _ _ (by omega), cell_flipCell_ne _ _ (by omega)]
    · rfl

/-- The sweep in the base order that leaves the bit `v` in the first cell, if the second cell is `0`. -/
def stepTo {m : ℕ} (v : Bool) (x : State (m + 1)) : State (m + 1) := sweep (baseOrder m) (xor v (x 0)) x

theorem stepTo_zero {m : ℕ} (v : Bool) {x : State (m + 1)} (hx : cell x 1 = false) : cell (stepTo v x) 0 = v := by
  rw [stepTo, sweep_base_zero, hx, cell_zero]
  cases v <;> cases x 0 <;> rfl

theorem rateKernel_base {m : ℕ} (a b : ℝ) (x y : State (m + 1)) :
    rateKernel a b (baseOrder m) x y = flipRate a b x 0 * (if tailSweep (flipCell 0 x) = y then 1 else 0) +
      (1 - flipRate a b x 0) * (if tailSweep x = y then 1 else 0) := by
  have h : ∀ i ∈ tailCells m, i.val ≠ 0 := fun i hi => (mem_tailCells i).1 hi
  rw [rateKernel_eq_listKernel, baseList, listKernel_cons, siteKernel_mul, listKernel_of_ne a b false _ h,
    listKernel_of_ne a b false _ h]
  rfl

/-- If the second cell is `1`, the step does not depend on the random choice. -/
theorem rateKernel_base_one {m : ℕ} (a b : ℝ) {x : State (m + 1)} (hx : cell x 1 = true) (y : State (m + 1)) :
    rateKernel a b (baseOrder m) x y = if sweep (baseOrder m) false x = y then 1 else 0 := by
  have h : flipRate a b x 0 = 1 := by
    unfold flipRate
    rw [ite_eq_left (show (0 : Fin (m + 1)).val = 0 from rfl), rightNbr_eq_cell]
    exact ite_eq_left hx
  rw [rateKernel_base, h, sweep_base, hx]
  simp

/-- If the second cell is `0`, the first cell becomes `v` with probability `K(x_1, 1 - v)`. -/
theorem rateKernel_base_zero {m : ℕ} (a b : ℝ) {x : State (m + 1)} (hx : cell x 1 = false) (y : State (m + 1)) :
    rateKernel a b (baseOrder m) x y =
      ∑ v : Bool, letterKernel a b (x 0) (!v) * (if stepTo v x = y then 1 else 0) := by
  have h : flipRate a b x 0 = if x 0 then b else a := by
    unfold flipRate
    rw [ite_eq_left (show (0 : Fin (m + 1)).val = 0 from rfl), rightNbr_eq_cell]
    exact ite_eq_right (by rw [show (0 : Fin (m + 1)).val + 1 = 1 from rfl, hx]; decide)
  rw [rateKernel_base, h, Fintype.sum_bool]
  unfold stepTo
  rw [sweep_base, sweep_base, hx]
  cases x 0 <;> simp [letterKernel, add_comm]

theorem exists_sweep_of_pos {m : ℕ} {a b : ℝ} {x y : State (m + 1)} (h : rateKernel a b (baseOrder m) x y ≠ 0) :
    ∃ L, y = sweep (baseOrder m) L x := by
  cases hx : cell x 1
  · rw [rateKernel_base_zero a b hx] at h
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨xor v (x 0), ?_⟩
    by_contra hc
    exact hv (by rw [ite_eq_right fun he => hc he.symm, mul_zero])
  · rw [rateKernel_base_one a b hx] at h
    refine ⟨false, ?_⟩
    by_contra hc
    exact h (ite_eq_right fun he => hc he.symm)

end CutoffRuleCellularAutomatonDriven
