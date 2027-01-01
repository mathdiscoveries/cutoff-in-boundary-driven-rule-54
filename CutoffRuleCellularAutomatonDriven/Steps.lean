/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CutoffRuleCellularAutomatonDriven.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Single updates and sweeps

The matrix of a single update acts on a matrix by mixing two of its rows. The updates of two different cells that are not
neighbours commute, and the update of any cell but the first is a permutation of the states. For rates `a = b = p` the
product of the single updates is the transition matrix for random bits.
-/

@[expose] public section

namespace CutoffRuleCellularAutomatonDriven

variable {n : ℕ}

/-- The state `x` with cell `i` flipped. -/
def flipCell (i : Fin n) (x : State n) : State n := Function.update x i (!x i)

/-- The product of the matrices of the single updates of the cells in the list `l`; the first cell is updated first. -/
noncomputable def listKernel (a b : ℝ) (l : List (Fin n)) : Matrix (State n) (State n) ℝ :=
  (l.map (siteKernel a b)).prod

theorem siteKernel_mul (a b : ℝ) (i : Fin n) (B : Matrix (State n) (State n) ℝ) (x y : State n) :
    (siteKernel a b i * B) x y =
      flipRate a b x i * B (flipCell i x) y + (1 - flipRate a b x i) * B x y := by
  simp only [Matrix.mul_apply, siteKernel, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, flipCell]

theorem siteKernel_apply (a b : ℝ) (i : Fin n) (x y : State n) :
    siteKernel a b i x y = flipRate a b x i * (if flipCell i x = y then 1 else 0) +
      (1 - flipRate a b x i) * (if x = y then 1 else 0) := by
  unfold siteKernel flipCell
  split_ifs <;> simp

theorem flipRate_flipCell (a b : ℝ) {i j : Fin n} (x : State n) (h : i ≠ j) (h1 : i.val + 1 ≠ j.val)
    (h2 : j.val + 1 ≠ i.val) : flipRate a b (flipCell i x) j = flipRate a b x j := by
  have hj : flipCell i x j = x j := Function.update_of_ne (Ne.symm h) _ _
  have hr : rightNbr (flipCell i x) j = rightNbr x j := by
    unfold rightNbr
    split_ifs with hs
    · exact Function.update_of_ne (by intro he; exact h2 (congrArg Fin.val he)) _ _
    · rfl
  have hl : j.val ≠ 0 → leftNbr false (flipCell i x) j = leftNbr false x j := by
    intro h0
    unfold leftNbr
    rw [ite_eq_right h0, ite_eq_right h0]
    refine Function.update_of_ne ?_ _ _
    intro he
    have := congrArg Fin.val he
    simp only at this
    omega
  unfold flipRate
  rw [hj, hr]
  by_cases h0 : j.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0, hl h0]

theorem flipCell_comm {i j : Fin n} (h : i ≠ j) (x : State n) :
    flipCell i (flipCell j x) = flipCell j (flipCell i x) := by
  unfold flipCell
  rw [Function.update_of_ne h, Function.update_of_ne (Ne.symm h), Function.update_comm h]

theorem siteKernel_commute (a b : ℝ) {i j : Fin n} (h : i ≠ j) (h1 : i.val + 1 ≠ j.val)
    (h2 : j.val + 1 ≠ i.val) : Commute (siteKernel a b i) (siteKernel a b j) := by
  ext x y
  rw [siteKernel_mul, siteKernel_mul]
  simp only [siteKernel_apply, flipRate_flipCell a b x h h1 h2, flipRate_flipCell a b x (Ne.symm h) h2 h1,
    flipCell_comm h]
  ring

/-- An update of a cell other than the first is deterministic and does not read the left bit. -/
theorem siteKernel_mul_of_ne (a b : ℝ) {i : Fin n} (hi : i.val ≠ 0) (L : Bool)
    (B : Matrix (State n) (State n) ℝ) (x y : State n) :
    (siteKernel a b i * B) x y = B (update L x i) y := by
  have hl : leftNbr L x i = leftNbr false x i := by unfold leftNbr; rw [ite_eq_right hi, ite_eq_right hi]
  rw [siteKernel_mul, flipRate, ite_eq_right hi, update, hl]
  cases h : (leftNbr false x i || rightNbr x i)
  · simp
  · simp [flipCell]

theorem listKernel_nil (a b : ℝ) (x y : State n) : listKernel a b [] x y = if x = y then 1 else 0 := by
  simp [listKernel, Matrix.one_apply]

theorem listKernel_cons (a b : ℝ) (i : Fin n) (l : List (Fin n)) :
    listKernel a b (i :: l) = siteKernel a b i * listKernel a b l := by
  simp [listKernel]

theorem listKernel_append (a b : ℝ) (l l' : List (Fin n)) :
    listKernel a b (l ++ l') = listKernel a b l * listKernel a b l' := by
  simp [listKernel]

theorem rateKernel_eq_listKernel (a b : ℝ) (σ : Equiv.Perm (Fin n)) :
    rateKernel a b σ = listKernel a b ((List.finRange n).map σ) := by
  simp [rateKernel, listKernel, Function.comp_def]

/-- The updates of the cells in the list `l`, one after the other, with left bit `L`. -/
def listSweep (L : Bool) (l : List (Fin n)) (x : State n) : State n := l.foldl (update L) x

theorem sweep_eq_listSweep (σ : Equiv.Perm (Fin n)) (L : Bool) (x : State n) :
    sweep σ L x = listSweep L ((List.finRange n).map σ) x := by
  simp [sweep, listSweep, List.foldl_map]

/-- A list of updates that leaves out the first cell is a deterministic map. -/
theorem listKernel_of_ne (a b : ℝ) (L : Bool) (l : List (Fin n)) (hl : ∀ i ∈ l, i.val ≠ 0) (x y : State n) :
    listKernel a b l x y = if listSweep L l x = y then 1 else 0 := by
  induction l generalizing x with
  | nil => exact listKernel_nil a b x y
  | cons i l ih =>
    rw [listKernel_cons, siteKernel_mul_of_ne a b (hl i (by simp)) L, ih fun j hj => hl j (by simp [hj])]
    rfl

theorem update_first (L : Bool) (x : State n) (i : Fin n) (hi : i.val = 0) :
    update L x i = if (L || rightNbr x i) then flipCell i x else x := by
  unfold update leftNbr
  rw [ite_eq_left hi]
  cases h : (L || rightNbr x i)
  · simp
  · simp [flipCell]

/-- The formula `P = (1 - p) P_0 + p P_1` for a list of updates of distinct cells
that contains the first cell. -/
theorem listKernel_random (p : ℝ) (l : List (Fin n)) (hl : l.Nodup) (i₀ : Fin n) (hi : i₀.val = 0) (h : i₀ ∈ l)
    (x y : State n) : listKernel p p l x y =
      (if listSweep true l x = y then p else 0) + (if listSweep false l x = y then 1 - p else 0) := by
  induction l generalizing x with
  | nil => simp at h
  | cons i l ih =>
    rw [listKernel_cons]
    have hnd := List.nodup_cons.1 hl
    by_cases h0 : i = i₀
    · subst h0
      have hne : ∀ j ∈ l, j.val ≠ 0 := by
        intro j hj hj0
        exact hnd.1 (by rwa [Fin.ext (hi.trans hj0.symm)])
      rw [siteKernel_mul, listKernel_of_ne p p false l hne, listKernel_of_ne p p false l hne]
      have e : ∀ L z, listSweep L (i :: l) z = listSweep false l (update L z i) := by
        intro L z
        have := listKernel_of_ne 0 0 L l hne (update L z i) (listSweep false l (update L z i))
        rw [listKernel_of_ne 0 0 false l hne, ite_eq_left rfl] at this
        by_contra hc
        rw [ite_eq_right (show ¬ listSweep L l (update L z i) = _ from hc)] at this
        exact one_ne_zero this
      rw [e, e, update_first _ _ _ hi, update_first _ _ _ hi, flipRate, ite_eq_left hi]
      cases hr : rightNbr x i
      · cases hx : x i <;> simp
      · simp only [Bool.or_true, ite_true]
        split_ifs <;> ring
    · have hi' : i.val ≠ 0 := fun hc => h0 (Fin.ext (hc.trans hi.symm))
      have hm : i₀ ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm h0
        · exact h
      have ht : update true x i = update false x i := by
        unfold update leftNbr; rw [ite_eq_right hi', ite_eq_right hi']
      rw [siteKernel_mul_of_ne p p hi' false, ih hnd.2 hm]
      change _ = (if listSweep true l (update true x i) = y then p else 0) +
        (if listSweep false l (update false x i) = y then 1 - p else 0)
      rw [ht]

theorem rateKernel_random {m : ℕ} (p : ℝ) (σ : Equiv.Perm (Fin (m + 1))) : rateKernel p p σ = bitKernel p σ := by
  ext x y
  rw [rateKernel_eq_listKernel, bitKernel, sweep_eq_listSweep, sweep_eq_listSweep]
  refine listKernel_random p _ ((List.nodup_finRange _).map σ.injective) 0 rfl ?_ x y
  exact List.mem_map.2 ⟨σ.symm 0, List.mem_finRange _, by simp⟩

theorem update_involutive (L : Bool) (i : Fin n) (x : State n) : update L (update L x i) i = x := by
  have hr : rightNbr (update L x i) i = rightNbr x i := by
    unfold rightNbr
    split_ifs
    · exact Function.update_of_ne (by intro he; have := congrArg Fin.val he; simp at this) _ _
    · rfl
  have hl : leftNbr L (update L x i) i = leftNbr L x i := by
    unfold leftNbr
    split_ifs with h
    · rfl
    · refine Function.update_of_ne ?_ _ _
      intro he
      have := congrArg Fin.val he
      simp only at this
      omega
  have hi : update L x i i = xor (x i) (leftNbr L x i || rightNbr x i) := Function.update_self _ _ _
  conv_lhs => rw [update, hl, hr, hi]
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj, update, Function.update_of_ne hj]

theorem listSweep_bijective (L : Bool) (l : List (Fin n)) : Function.Bijective (listSweep L l) := by
  induction l with
  | nil => exact Function.bijective_id
  | cons i l ih =>
    exact ih.comp (Function.Involutive.bijective (f := fun x => update L x i) (update_involutive L i))

theorem sweep_bijective (σ : Equiv.Perm (Fin n)) (L : Bool) : Function.Bijective (sweep σ L) := by
  have : sweep σ L = listSweep L ((List.finRange n).map σ) := funext (sweep_eq_listSweep σ L)
  rw [this]
  exact listSweep_bijective _ _

end CutoffRuleCellularAutomatonDriven
