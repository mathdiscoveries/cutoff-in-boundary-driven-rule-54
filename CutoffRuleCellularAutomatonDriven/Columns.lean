/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CutoffRuleCellularAutomatonDriven.Defs
public import Mathlib.Logic.Function.Iterate

/-!
# Runs of the row in the base order

A run records the bits `X t i` of cell `i` (numbered from `0`) after `t` sweeps in the base order. The first cell is free
whenever the second cell is `0`. A time at which the second cell is `0` is called a visit, and `nxt X t` is the visit that
follows the visit `t`. For a run of a row of `m + 1 ≥ 2` cells and a visit `t`:

* `nxt_eq`: the time from `t` to the next visit is `1 + v + y`, where `v` is the first cell after the sweep at time `t`
  and `y` is the first cell at the next visit;
* `shift_rule`: the first cell at the `m`-th visit after `t` is `1 - v`;
* `letters_det`: the letters at the first `m` visits from `t` on are determined by the state at time `t`;
* `state_det`: they determine that state.

The proofs go by induction on the number of cells. For a row of at least three cells, `innerRow` leaves
out the cell `0` and puts the cell `1` at time `t` together with the cells `2, 3, …` at time `t + 1`. This is again a run,
and it has exactly one visit from each visit of the full row up to, and not including, the next one.
-/

@[expose] public section

namespace CutoffRuleCellularAutomatonDriven

/-- `X t i` is the bit of cell `i` after `t` sweeps in the base order, for a row of the cells `0, …, m` with right wall
`1`. All cells beyond the wall are given the value `1`. The rule for the first cell applies when the second cell is `1`,
and otherwise the first cell is free. -/
structure IsRun (m : ℕ) (X : ℕ → ℕ → Bool) : Prop where
  wall : ∀ t i, m < i → X t i = true
  first : ∀ t, X t 1 = true → X (t + 1) 0 = !X t 0
  second : ∀ t, X (t + 1) 1 = xor (X t 1) (X (t + 1) 0 || X (t + 1) 2)
  rest : ∀ t i, 2 ≤ i → i ≤ m → X (t + 1) i = xor (X t i) (X t (i - 1) || X (t + 1) (i + 1))

/-- The visit that follows the visit `t`. -/
def nxt (X : ℕ → ℕ → Bool) (t : ℕ) : ℕ :=
  if X (t + 1) 1 = false then t + 1 else if X (t + 2) 1 = false then t + 2 else t + 3

/-- The row without its first cell. Its cells `1, 2, …` are taken one sweep later, because in the base order they are
updated before the second cell. -/
def innerRow (X : ℕ → ℕ → Bool) (t i : ℕ) : Bool := if i = 0 then X t 1 else X (t + 1) (i + 1)

/-- The visit of the inner row that belongs to the visit `t`. -/
def innerVisit (X : ℕ → ℕ → Bool) (t : ℕ) : ℕ := if X (t + 1) 2 = false then t else t + 1

theorem IsRun.inner {m : ℕ} {X : ℕ → ℕ → Bool} (h : IsRun (m + 1) X) (hm : 1 ≤ m) : IsRun m (innerRow X) where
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

/-- The macro step for a row of at least three cells, read off from the first three cells. -/
theorem macro_step {p q r : ℕ → Bool} (h1 : ∀ t, q t = true → p (t + 1) = !p t)
    (h2 : ∀ t, q (t + 1) = xor (q t) (p (t + 1) || r t)) (h3 : ∀ t, q (t + 1) = true → r (t + 1) = !r t)
    (t : ℕ) (ht : q t = false) :
    let t' := if q (t + 1) = false then t + 1 else if q (t + 2) = false then t + 2 else t + 3
    let s := fun t => if r t = false then t else t + 1
    q t' = false ∧ t' = t + 1 + (p (t + 1)).toNat + (p t').toNat ∧ r (s t) = false ∧ q (s t + 1) = p (t + 1) ∧
      p t' = q (s t) ∧ (q (s t) = !decide (s t = t)) ∧
      (if r (s t + 1) = false then s t + 1 else if r (s t + 2) = false then s t + 2 else s t + 3) = s t' := by
  have a1 := h1 (t + 1)
  have a2 := h1 (t + 2)
  have b0 := h2 t
  have b1 := h2 (t + 1)
  have b2 := h2 (t + 2)
  have b3 := h2 (t + 3)
  have c0 := h3 t
  have c1 := h3 (t + 1)
  have c2 := h3 (t + 2)
  have c3 := h3 (t + 3)
  simp only [add_assoc, Nat.reduceAdd] at a1 a2 b0 b1 b2 b3 c0 c1 c2 c3
  rw [ht] at b0
  cases hr : r t <;> cases hv : p (t + 1) <;> simp only [hr, hv] at b0 a1 b1 c0 <;>
    simp only [Bool.or_false, Bool.or_true, Bool.xor_false, Bool.xor_true, Bool.false_xor,
      Bool.not_false, Bool.not_true, forall_const, b0, Bool.false_eq_true, false_implies] at a1 b1 c0
  · -- the next visit is `t + 1`
    cases hr1 : r (t + 1) <;> simp_all
  · -- the next visit is `t + 2`
    cases hr1 : r (t + 2) <;> simp_all
  · -- the next visit is `t + 2`
    cases hr1 : r (t + 2) <;> simp_all
  · -- the next visit is `t + 3`
    cases hr1 : r (t + 3) <;> simp_all

theorem IsRun.macro {m : ℕ} {X : ℕ → ℕ → Bool} (h : IsRun (m + 1) X) (hm : 1 ≤ m) {t : ℕ} (ht : X t 1 = false) :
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

/-- The step from one visit to the next for a row of two cells. -/
theorem IsRun.macro_two {X : ℕ → ℕ → Bool} (h : IsRun 1 X) {t : ℕ} (ht : X t 1 = false) :
    X (nxt X t) 1 = false ∧ nxt X t = t + 1 + (X (t + 1) 0).toNat + (X (nxt X t) 0).toNat ∧
      X (nxt X t) 0 = !X (t + 1) 0 := by
  have w := fun t => h.wall t 2 (by omega)
  have b0 : X (t + 1) 1 = true := by rw [h.second, ht, w]; simp
  have b1 : X (t + 2) 1 = false := by rw [h.second (t + 1), b0, w]; simp
  have a1 : X (t + 2) 0 = !X (t + 1) 0 := h.first (t + 1) b0
  have e : nxt X t = t + 2 := by simp [nxt, b0, b1]
  rw [e, b1, a1]
  cases X (t + 1) 0 <;> simp

theorem IsRun.visit_nxt {m : ℕ} (hm : 1 ≤ m) {X : ℕ → ℕ → Bool} (h : IsRun m X) {t : ℕ} (ht : X t 1 = false) :
    X (nxt X t) 1 = false := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (h.macro_two ht).1
  · exact (h.macro hk ht).1

theorem IsRun.nxt_eq {m : ℕ} (hm : 1 ≤ m) {X : ℕ → ℕ → Bool} (h : IsRun m X) {t : ℕ} (ht : X t 1 = false) :
    nxt X t = t + 1 + (X (t + 1) 0).toNat + (X (nxt X t) 0).toNat := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (h.macro_two ht).2.1
  · exact (h.macro hk ht).2.1

theorem IsRun.visit_iterate {m : ℕ} (hm : 1 ≤ m) {X : ℕ → ℕ → Bool} (h : IsRun m X) {t : ℕ} (ht : X t 1 = false)
    (j : ℕ) : X ((nxt X)^[j] t) 1 = false := by
  induction j with
  | zero => exact ht
  | succ j ih => rw [Function.iterate_succ_apply']; exact h.visit_nxt hm ih

theorem IsRun.innerVisit_iterate {m : ℕ} {X : ℕ → ℕ → Bool} (h : IsRun (m + 1) X) (hm : 1 ≤ m) {t : ℕ}
    (ht : X t 1 = false) (j : ℕ) : innerVisit X ((nxt X)^[j] t) = (nxt (innerRow X))^[j] (innerVisit X t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact (h.macro hm (h.visit_iterate (by omega) ht j)).2.2.2.2.2.2.symm

/-- The letter at the visit after the visit number `j` is a letter of the inner row. -/
theorem IsRun.letter_succ {m : ℕ} {X : ℕ → ℕ → Bool} (h : IsRun (m + 1) X) (hm : 1 ≤ m) {t : ℕ}
    (ht : X t 1 = false) (j : ℕ) :
    X ((nxt X)^[j + 1] t) 0 = innerRow X ((nxt (innerRow X))^[j] (innerVisit X t)) 0 := by
  rw [Function.iterate_succ_apply', ← h.innerVisit_iterate hm ht]
  exact (h.macro hm (h.visit_iterate (by omega) ht j)).2.2.2.2.1

/-- Formula (1): the letter at the `m`-th visit after `t` is `1 - v`, where `v` is the first cell after the sweep at the
visit `t`. -/
theorem IsRun.shift_rule {m : ℕ} (hm : 1 ≤ m) {X : ℕ → ℕ → Bool} (h : IsRun m X) {t : ℕ} (ht : X t 1 = false) :
    X ((nxt X)^[m] t) 0 = !X (t + 1) 0 := by
  induction m, hm using Nat.le_induction generalizing X t with
  | base => exact (h.macro_two ht).2.2
  | succ m hm ih =>
    obtain ⟨-, -, h3, h4, -, -, -⟩ := h.macro hm ht
    rw [h.letter_succ hm ht, ih (h.inner hm) h3, ← h4]
    rfl

/-! ## Visits -/

theorem nxt_between (X : ℕ → ℕ → Bool) (t s : ℕ) (h1 : t < s) (h2 : s < nxt X t) : X s 1 = true := by
  unfold nxt at h2
  split_ifs at h2 with h3 h4
  · omega
  · obtain rfl : s = t + 1 := by omega
    simpa using h3
  · obtain rfl | rfl : s = t + 1 ∨ s = t + 2 := by omega
    · simpa using h3
    · simpa using h4

theorem lt_nxt (X : ℕ → ℕ → Bool) (t : ℕ) : t < nxt X t := by
  unfold nxt
  split_ifs <;> omega

theorem nxt_shift (X : ℕ → ℕ → Bool) (N t : ℕ) : nxt (fun t => X (N + t)) t + N = nxt X (N + t) := by
  unfold nxt
  simp only [← add_assoc]
  split_ifs <;> omega

theorem nxt_iterate_shift (X : ℕ → ℕ → Bool) (N t j : ℕ) :
    N + (nxt fun t => X (N + t))^[j] t = (nxt X)^[j] (N + t) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← nxt_shift, add_comm]

/-- The first visit at or after time `0`. -/
def firstVisit (X : ℕ → ℕ → Bool) : ℕ := if X 0 1 = false then 0 else if X 1 1 = false then 1 else 2

/-- `ρ ≤ 2` in Lemma 2. -/
theorem IsRun.visit_firstVisit {m : ℕ} {X : ℕ → ℕ → Bool} (h : IsRun m X) : X (firstVisit X) 1 = false := by
  unfold firstVisit
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · simp only [Bool.not_eq_false] at h0 h1
    have a := h.second 0
    have b := h.first 1 h1
    have c := h.second 1
    simp only [zero_add, h0, h1, Nat.reduceAdd] at a b c
    cases h2 : X 1 0
    · simp [c, b, h2]
    · simp [h2] at a

theorem firstVisit_before (X : ℕ → ℕ → Bool) (s : ℕ) (h : s < firstVisit X) : X s 1 = true := by
  unfold firstVisit at h
  split_ifs at h with h0 h1
  · omega
  · obtain rfl : s = 0 := by omega
    simpa using h0
  · obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · simpa using h0
    · simpa using h1

/-- A visit after `t` without visits in between is the next one. -/
theorem IsRun.nxt_unique {m : ℕ} (hm : 1 ≤ m) {X : ℕ → ℕ → Bool} (h : IsRun m X) {t s : ℕ} (ht : X t 1 = false)
    (hts : t < s) (hs : X s 1 = false) (hb : ∀ u, t < u → u < s → X u 1 = true) : nxt X t = s := by
  rcases lt_trichotomy (nxt X t) s with h1 | h1 | h1
  · have := hb _ (lt_nxt X t) h1
    rw [h.visit_nxt hm ht] at this
    exact absurd this (by decide)
  · exact h1
  · have := nxt_between X t s hts h1
    rw [hs] at this
    exact absurd this (by decide)

theorem IsRun.firstVisit_unique {m : ℕ} {X : ℕ → ℕ → Bool} (h : IsRun m X) {s : ℕ}
    (hs : X s 1 = false) (hb : ∀ u, u < s → X u 1 = true) : firstVisit X = s := by
  rcases lt_trichotomy (firstVisit X) s with h1 | h1 | h1
  · have := hb _ h1
    rw [h.visit_firstVisit] at this
    exact absurd this (by decide)
  · exact h1
  · have := firstVisit_before X s h1
    rw [hs] at this
    exact absurd this (by decide)

theorem IsRun.shift {m : ℕ} {X : ℕ → ℕ → Bool} (h : IsRun m X) (N : ℕ) : IsRun m fun t => X (N + t) where
  wall _ := h.wall _
  first t := h.first (N + t)
  second t := h.second (N + t)
  rest t := h.rest (N + t)

/-! ## The state and the letters determine each other -/

theorem IsRun.right_det {m : ℕ} {X Y : ℕ → ℕ → Bool} (hX : IsRun m X) (hY : IsRun m Y) {t : ℕ}
    (h : ∀ i, X t i = Y t i) (i : ℕ) (hi : 2 ≤ i) : X (t + 1) i = Y (t + 1) i := by
  by_cases him : m < i
  · rw [hX.wall _ _ him, hY.wall _ _ him]
  · obtain ⟨d, hd⟩ : ∃ d, m - i = d := ⟨_, rfl⟩
    induction d generalizing i with
    | zero =>
      rw [hX.rest t i hi (by omega), hY.rest t i hi (by omega), h, h, hX.wall _ (i + 1) (by omega),
        hY.wall _ (i + 1) (by omega)]
    | succ d ih =>
      rw [hX.rest t i hi (by omega), hY.rest t i hi (by omega), h, h, ih (i + 1) (by omega) (by omega) (by omega)]

theorem IsRun.step_det {m : ℕ} {X Y : ℕ → ℕ → Bool} (hX : IsRun m X) (hY : IsRun m Y) {t : ℕ}
    (h : ∀ i, X t i = Y t i) (h1 : X t 1 = true) (i : ℕ) : X (t + 1) i = Y (t + 1) i := by
  have h0 : X (t + 1) 0 = Y (t + 1) 0 := by rw [hX.first t h1, hY.first t (by rw [← h, h1]), h]
  have h2 := hX.right_det hY h 2 le_rfl
  match i with
  | 0 => exact h0
  | 1 => rw [hX.second, hY.second, h, h0, h2]
  | i + 2 => exact hX.right_det hY h _ (by omega)

theorem IsRun.left_det {m : ℕ} {X Y : ℕ → ℕ → Bool} (hX : IsRun m X) (hY : IsRun m Y) {t : ℕ}
    (h : ∀ i, 2 ≤ i → X (t + 1) i = Y (t + 1) i) (h1 : X t 1 = Y t 1) (i : ℕ) (hi : 1 ≤ i) : X t i = Y t i := by
  induction i, hi using Nat.le_induction with
  | base => exact h1
  | succ i hi ih =>
    by_cases him : m < i + 1
    · rw [hX.wall _ _ him, hY.wall _ _ him]
    · have a := hX.rest t (i + 1) (by omega) (by omega)
      have b := hY.rest t (i + 1) (by omega) (by omega)
      rw [h _ (by omega), h _ (by omega), b, Nat.add_sub_cancel, ih] at a
      exact (Bool.xor_left_inj.1 a).symm

theorem IsRun.back_det {m : ℕ} {X Y : ℕ → ℕ → Bool} (hX : IsRun m X) (hY : IsRun m Y) {t : ℕ}
    (h : ∀ i, X (t + 1) i = Y (t + 1) i) (h1 : X t 1 = true) (h1' : Y t 1 = true) (i : ℕ) : X t i = Y t i := by
  match i with
  | 0 =>
    have a := hX.first t h1
    rw [h, hY.first t h1'] at a
    exact (Bool.not_inj a).symm
  | i + 1 => exact hX.left_det hY (fun i _ => h i) (h1.trans h1'.symm) _ (by omega)

theorem innerVisit_congr {X Y : ℕ → ℕ → Bool} {t : ℕ} (h : X (t + 1) 2 = Y (t + 1) 2) :
    innerVisit X t = innerVisit Y t := by unfold innerVisit; rw [h]

/-- The state at a visit determines the letters at that visit and at the next `m - 1` visits, whatever the free choices
are. -/
theorem IsRun.letters_det {m : ℕ} (hm : 1 ≤ m) {X Y : ℕ → ℕ → Bool} (hX : IsRun m X) (hY : IsRun m Y) {t : ℕ}
    (h : ∀ i, X t i = Y t i) (ht : X t 1 = false) (j : ℕ) (hj : j < m) :
    X ((nxt X)^[j] t) 0 = Y ((nxt Y)^[j] t) 0 := by
  induction m, hm using Nat.le_induction generalizing X Y t j with
  | base =>
    obtain rfl : j = 0 := by omega
    exact h 0
  | succ m hm ih =>
    match j with
    | 0 => exact h 0
    | j + 1 =>
      have ht' : Y t 1 = false := by rw [← h, ht]
      have hr := hX.right_det hY h
      have hs := innerVisit_congr (hr 2 le_rfl)
      rw [hX.letter_succ hm ht, hY.letter_succ hm ht', ← hs]
      have h0 : ∀ i, innerRow X t i = innerRow Y t i := by
        intro i
        unfold innerRow
        split_ifs with hi
        · exact h 1
        · exact hr _ (by omega)
      refine ih (hX.inner hm) (hY.inner hm) ?_ (hX.macro hm ht).2.2.1 j (by omega)
      by_cases hc : X (t + 1) 2 = false
      · rw [innerVisit, ite_eq_left hc]; exact h0
      · rw [innerVisit, ite_eq_right hc]
        exact (hX.inner hm).step_det (hY.inner hm) h0 (by simpa [innerRow] using hc)

/-- The letters at a visit and at the next `m - 1` visits determine the state at that visit. -/
theorem IsRun.state_det {m : ℕ} (hm : 1 ≤ m) {X Y : ℕ → ℕ → Bool} (hX : IsRun m X) (hY : IsRun m Y) {t : ℕ}
    (ht : X t 1 = false) (ht' : Y t 1 = false) (h : ∀ j < m, X ((nxt X)^[j] t) 0 = Y ((nxt Y)^[j] t) 0) (i : ℕ) :
    X t i = Y t i := by
  induction m, hm using Nat.le_induction generalizing X Y t i with
  | base =>
    match i with
    | 0 => exact h 0 one_pos
    | 1 => rw [ht, ht']
    | i + 2 => rw [hX.wall _ _ (by omega), hY.wall _ _ (by omega)]
  | succ m hm ih =>
    obtain ⟨-, -, a3, -, a5, a6, -⟩ := hX.macro hm ht
    obtain ⟨-, -, b3, -, b5, b6, -⟩ := hY.macro hm ht'
    have h1 : X (nxt X t) 0 = Y (nxt Y t) 0 := h 1 (by omega)
    rw [a5, b5, a6, b6] at h1
    have hiff : innerVisit X t = t ↔ innerVisit Y t = t := by simpa using h1
    have hs : innerVisit X t = innerVisit Y t := by
      unfold innerVisit at hiff ⊢
      split_ifs at hiff ⊢ <;> simp_all
    have key : ∀ i, innerRow X (innerVisit X t) i = innerRow Y (innerVisit X t) i := by
      refine ih (hX.inner hm) (hY.inner hm) a3 (by rw [hs]; exact b3) fun j hj => ?_
      have := h (j + 1) (by omega)
      rwa [hX.letter_succ hm ht, hY.letter_succ hm ht', ← hs] at this
    have h0 : ∀ i, innerRow X t i = innerRow Y t i := by
      by_cases hc : X (t + 1) 2 = false
      · rwa [innerVisit, ite_eq_left hc] at key
      · have hc' : ¬ Y (t + 1) 2 = false := by
          intro hc'
          have : innerVisit Y t = t := by rw [innerVisit, ite_eq_left hc']
          rw [← hs, innerVisit, ite_eq_right hc] at this
          omega
        rw [innerVisit, ite_eq_right hc] at key
        exact (hX.inner hm).back_det (hY.inner hm) key (by simpa [innerRow] using hc) (by simpa [innerRow] using hc')
    match i with
    | 0 => exact h 0 (by omega)
    | i + 1 =>
      refine hX.left_det hY (fun i hi => ?_) (ht.trans ht'.symm) _ (by omega)
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have := h0 k
      unfold innerRow at this
      rwa [ite_eq_right (by omega), ite_eq_right (by omega)] at this

/-- Sweeps with second cell `1` are deterministic, so two runs from one state agree up to the first visit. -/
theorem IsRun.firstVisit_det {m : ℕ} {X Y : ℕ → ℕ → Bool} (hX : IsRun m X) (hY : IsRun m Y)
    (h : ∀ i, X 0 i = Y 0 i) : firstVisit X = firstVisit Y ∧ ∀ i, X (firstVisit X) i = Y (firstVisit X) i := by
  have key : ∀ t, t ≤ firstVisit X → ∀ i, X t i = Y t i := by
    intro t
    induction t with
    | zero => exact fun _ => h
    | succ t ih => exact fun ht => hX.step_det hY (ih (by omega)) (firstVisit_before X t (by omega))
  refine ⟨(hY.firstVisit_unique ?_ fun u hu => ?_).symm, key _ le_rfl⟩
  · rw [← key _ le_rfl, hX.visit_firstVisit]
  · rw [← key _ hu.le, firstVisit_before X u hu]

end CutoffRuleCellularAutomatonDriven
