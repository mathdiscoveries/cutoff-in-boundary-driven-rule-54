/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CutoffRuleCellularAutomatonDriven.BaseSweep
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The coordinates of a state

For a row of `m + 1 ≥ 2` cells the coordinates `ρ` and `w` can be read off along any path of the chain in the base order
(`coordinates_of_path`). Together they determine the state (`coordinates_injective`), and `ρ ≤ 1 - w_(m-1) + w_0`
(`rho_le`). That every pair with this bound occurs is proved in `Words`. A step from a state with second cell `1` lowers `ρ` by
one and keeps the word. A step from a state with second cell `0` that leaves the bit `v` in the first cell replaces the
word `(w_0, …, w_(m-1))` by `(w_1, …, w_(m-1), 1 - v)`.
-/

@[expose] public section

namespace CutoffRuleCellularAutomatonDriven

variable {m : ℕ}

theorem zeroBitRun_isPath (x : State (m + 1)) : IsPath (zeroBitRun x) := fun _ =>
  ⟨false, Function.iterate_succ_apply' _ _ _⟩

theorem IsPath.shift {X : ℕ → State (m + 1)} (h : IsPath X) (N : ℕ) : IsPath fun t => X (N + t) := fun t => h (N + t)

/-- The visits of a run are the numbers `nxt^[i]` of its first visit, in increasing order. -/
theorem visitTime_eq_iterate (hm : 1 ≤ m) {X : ℕ → State (m + 1)} (h : IsPath X) (i : ℕ) :
    visitTime X i = (nxt fun t => cell (X t))^[i] (firstVisit fun t => cell (X t)) := by
  have hr := h.isRun hm
  set Y : ℕ → ℕ → Bool := fun t => cell (X t) with hY
  have hv : ∀ j, Y ((nxt Y)^[j] (firstVisit Y)) 1 = false := hr.visit_iterate hm hr.visit_firstVisit
  have hmono : StrictMono fun j => (nxt Y)^[j] (firstVisit Y) := strictMono_nat_of_lt_succ fun j => by
    rw [Function.iterate_succ_apply']; exact lt_nxt _ _
  have hlast : ∀ i s, Y s 1 = false → (∀ k < i, (nxt Y)^[k] (firstVisit Y) < s) → (nxt Y)^[i] (firstVisit Y) ≤ s := by
    intro i s hs hk
    by_contra hc
    push Not at hc
    match i with
    | 0 =>
      have := firstVisit_before Y s hc
      rw [hs] at this
      exact absurd this (by decide)
    | i + 1 =>
      rw [Function.iterate_succ_apply'] at hc
      have := nxt_between Y _ s (hk i (by omega)) hc
      rw [hs] at this
      exact absurd this (by decide)
  unfold visitTime
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [Nat.nth_eq_sInf]
    apply le_antisymm
    · refine Nat.sInf_le ⟨hv i, fun k hk => ?_⟩
      rw [ih k hk]
      exact hmono hk
    · refine le_csInf ⟨_, hv i, fun k hk => by rw [ih k hk]; exact hmono hk⟩ ?_
      rintro s ⟨hs, hk⟩
      exact hlast i s hs fun k hk' => by rw [← ih k hk']; exact hk k hk'

/-- The value of the first cell at the visit number `i` of the run with left bits `0`, for every natural number `i`. -/
def letter (x : State (m + 1)) (i : ℕ) : Bool :=
  cell (zeroBitRun x ((nxt fun t => cell (zeroBitRun x t))^[i] (firstVisit fun t => cell (zeroBitRun x t)))) 0

theorem word_eq_letter (hm : 1 ≤ m) (x : State (m + 1)) (i : Fin m) : word x i = letter x i.val := by
  rw [word, visitTime_eq_iterate hm (zeroBitRun_isPath x), letter, cell_zero]

theorem rho_eq (hm : 1 ≤ m) (x : State (m + 1)) : rho x = firstVisit fun t => cell (zeroBitRun x t) := by
  rw [rho, visitTime_eq_iterate hm (zeroBitRun_isPath x)]
  rfl

theorem coordinates_of_path (hm : 1 ≤ m) {X : ℕ → State (m + 1)} (h : IsPath X) :
    firstVisit (fun t => cell (X t)) = rho (X 0) ∧
      ∀ i < m, cell (X ((nxt fun t => cell (X t))^[i] (rho (X 0)))) 0 = letter (X 0) i := by
  have h1 := h.isRun hm
  have h2 := (zeroBitRun_isPath (X 0)).isRun hm
  obtain ⟨h3, h4⟩ := h1.firstVisit_det h2 fun i => rfl
  rw [← rho_eq hm] at h3
  refine ⟨h3, fun i hi => ?_⟩
  rw [letter, ← rho_eq hm]
  rw [h3] at h4
  exact h1.letters_det hm h2 h4 (by rw [← h3]; exact h1.visit_firstVisit) i hi

theorem rho_eq_zero_iff (hm : 1 ≤ m) (x : State (m + 1)) : rho x = 0 ↔ cell x 1 = false := by
  rw [rho_eq hm]
  unfold firstVisit
  change (if cell x 1 = false then 0 else _) = 0 ↔ _
  split_ifs with h h' <;> simp [h]

theorem letter_zero (hm : 1 ≤ m) {x : State (m + 1)} (hx : cell x 1 = false) : letter x 0 = cell x 0 := by
  unfold letter
  rw [← rho_eq hm, (rho_eq_zero_iff hm x).2 hx]
  rfl

/-- The path that starts at `x` and continues with left bits `0` after a first sweep with left bit `L`. -/
def bitThenZero (L : Bool) (x : State (m + 1)) : ℕ → State (m + 1)
  | 0 => x
  | t + 1 => zeroBitRun (sweep (baseOrder m) L x) t

theorem bitThenZero_isPath (L : Bool) (x : State (m + 1)) : IsPath (bitThenZero L x) := fun t => by
  match t with
  | 0 => exact ⟨L, rfl⟩
  | t + 1 => exact zeroBitRun_isPath _ t

/-- A sweep from a state with second cell `1` lowers `ρ` by one and keeps the word. -/
theorem step_one (hm : 1 ≤ m) {x : State (m + 1)} (hx : cell x 1 = true) (L : Bool) :
    rho x = rho (sweep (baseOrder m) L x) + 1 ∧ ∀ i < m, letter (sweep (baseOrder m) L x) i = letter x i := by
  set z := sweep (baseOrder m) L x with hz
  have h := bitThenZero_isPath L x
  have hr := h.isRun hm
  obtain ⟨h1, h2⟩ := coordinates_of_path hm h
  have hs := h.shift 1
  obtain ⟨h3, h4⟩ := coordinates_of_path hm hs
  have e0 : bitThenZero L x 0 = x := rfl
  have e1 : bitThenZero L x (1 + 0) = z := rfl
  rw [e0] at h1 h2
  rw [e1] at h3 h4
  have key : rho x = rho z + 1 := by
    rw [← h1, ← h3]
    refine hr.firstVisit_unique ?_ fun u hu => ?_
    · rw [add_comm]
      exact (hs.isRun hm).visit_firstVisit
    · match u with
      | 0 => exact hx
      | u + 1 =>
        have := firstVisit_before (fun t => cell (bitThenZero L x (1 + t))) u (by omega)
        rwa [add_comm] at this
  refine ⟨key, fun i hi => ?_⟩
  rw [← h4 i hi, ← h2 i hi, key]
  rw [nxt_iterate_shift (fun t => cell (bitThenZero L x t)) 1, add_comm 1]

/-- The step from a state with second cell `0` that leaves the bit `v` in the first cell. -/
theorem step_zero (hm : 1 ≤ m) {x : State (m + 1)} (hx : cell x 1 = false) (v : Bool) :
    rho (stepTo v x) = v.toNat + (letter (stepTo v x) 0).toNat ∧
      (∀ i, i + 1 < m → letter (stepTo v x) i = letter x (i + 1)) ∧ letter (stepTo v x) (m - 1) = !v := by
  set z := stepTo v x with hz
  have h := bitThenZero_isPath (xor v (x 0)) x
  set X := bitThenZero (xor v (x 0)) x with hX
  have hr := h.isRun hm
  have hs := h.shift 1
  obtain ⟨-, h2⟩ := coordinates_of_path hm h
  obtain ⟨h3, h4⟩ := coordinates_of_path hm hs
  have e0 : X 0 = x := rfl
  have e1 : X (1 + 0) = z := rfl
  rw [e0, (rho_eq_zero_iff hm x).2 hx] at h2
  rw [e1] at h3 h4
  have hv : cell (X (0 + 1)) 0 = v := stepTo_zero v hx
  have hn : nxt (fun t => cell (X t)) 0 = rho z + 1 := by
    refine hr.nxt_unique hm hx (by omega) ?_ fun u hu hu' => ?_
    · rw [← h3, add_comm]
      exact (hs.isRun hm).visit_firstVisit
    · obtain ⟨k, rfl⟩ : ∃ k, u = 1 + k := ⟨u - 1, by omega⟩
      exact firstVisit_before (fun t => cell (X (1 + t))) k (by omega)
  have hl : ∀ i < m, letter z i = cell (X ((nxt fun t => cell (X t))^[i + 1] 0)) 0 := by
    intro i hi
    rw [← h4 i hi, Function.iterate_succ_apply, hn]
    rw [nxt_iterate_shift (fun t => cell (X t)) 1, add_comm 1]
  have hl0 := hl 0 (by omega)
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · have := hr.nxt_eq hm (t := 0) hx
    rw [hl0]
    simp only [zero_add, Function.iterate_one] at this hv ⊢
    rw [hv, hn] at this
    rw [hn]
    omega
  · rw [hl i (by omega), h2 _ hi]
  · rw [hl _ (by omega), show m - 1 + 1 = m by omega, hr.shift_rule hm (t := 0) hx]
    rw [hv]

theorem coordinates_injective (hm : 1 ≤ m) {x y : State (m + 1)} (hr : rho x = rho y)
    (hw : ∀ i < m, letter x i = letter y i) : x = y := by
  have hx := (zeroBitRun_isPath x).isRun hm
  have hy := (zeroBitRun_isPath y).isRun hm
  have vx := hx.visit_firstVisit
  have vy := hy.visit_firstVisit
  have key : ∀ i, cell (zeroBitRun x (rho x)) i = cell (zeroBitRun y (rho x)) i := by
    rw [← rho_eq hm] at vx vy
    refine hx.state_det hm hy vx (by rw [hr]; exact vy) fun j hj => ?_
    have := hw j hj
    unfold letter at this
    rwa [← rho_eq hm, ← rho_eq hm, ← hr] at this
  have back : ∀ k ≤ rho x, ∀ i, cell (zeroBitRun x (rho x - k)) i = cell (zeroBitRun y (rho x - k)) i := by
    intro k
    induction k with
    | zero => exact fun _ => key
    | succ k ih =>
      intro hk
      have e : rho x - (k + 1) + 1 = rho x - k := by omega
      refine hx.back_det hy (fun i => ?_) ?_ ?_
      · simp only [e]; exact ih (by omega) i
      · refine firstVisit_before (fun t => cell (zeroBitRun x t)) _ ?_
        rw [← rho_eq hm]; omega
      · refine firstVisit_before (fun t => cell (zeroBitRun y t)) _ ?_
        rw [← rho_eq hm]; omega
  have := back (rho x) le_rfl
  rw [Nat.sub_self] at this
  exact cell_injective this

/-- The bound (5) on `ρ`. The zero-bit run is periodic, so `x` also occurs after a visit `t`, and `ρ` is less than the
time from `t` to the next visit. -/
theorem rho_le (hm : 1 ≤ m) (x : State (m + 1)) :
    rho x + (letter x (m - 1)).toNat ≤ 1 + (letter x 0).toNat := by
  by_cases hx : cell x 1 = false
  · rw [(rho_eq_zero_iff hm x).2 hx]
    have := (letter x (m - 1)).toNat_le
    omega
  obtain ⟨N, hN, hper⟩ := (sweep_bijective (baseOrder m) false).injective.mem_periodicPts x
  have hper3 : zeroBitRun x (N * 3) = x := (hper.mul_const 3)
  have hrun := (zeroBitRun_isPath x).isRun hm
  set Y : ℕ → ℕ → Bool := fun t => cell (zeroBitRun x t) with hY
  have hshift : ∀ t, zeroBitRun x (N * 3 + t) = zeroBitRun x t := by
    intro t
    have : zeroBitRun x (N * 3 + t) = (sweep (baseOrder m) false)^[t] (zeroBitRun x (N * 3)) := by
      unfold zeroBitRun
      rw [add_comm (N * 3) t, Function.iterate_add_apply]
    rw [this, hper3]
    rfl
  have hYs : ∀ t, Y (N * 3 + t) = Y t := fun t => by simp only [hY, hshift]
  -- the last visit before the time `3 N`
  obtain ⟨t, htN, ht, hb⟩ : ∃ t < N * 3, Y t 1 = false ∧ ∀ u, t < u → u < N * 3 → Y u 1 = true := by
    have hv := (hrun.shift (N * 3 - 3)).visit_firstVisit
    have hle : firstVisit (fun t => Y (N * 3 - 3 + t)) ≤ 2 := by unfold firstVisit; split_ifs <;> omega
    set s := N * 3 - 3 + firstVisit (fun t => Y (N * 3 - 3 + t)) with hs
    have hex : ∃ k, Y (N * 3 - 1 - k) 1 = false := ⟨N * 3 - 1 - s, by
      rw [show N * 3 - 1 - (N * 3 - 1 - s) = s by omega]; exact hv⟩
    classical
    have hk := Nat.find_spec hex
    have hk' : Nat.find hex ≤ N * 3 - 1 - s := Nat.find_min' hex (by
      rw [show N * 3 - 1 - (N * 3 - 1 - s) = s by omega]; exact hv)
    refine ⟨N * 3 - 1 - Nat.find hex, by omega, hk, fun u hu hu' => ?_⟩
    have := Nat.find_min hex (m := N * 3 - 1 - u) (by omega)
    rw [show N * 3 - 1 - (N * 3 - 1 - u) = u by omega] at this
    simpa using this
  have hrho := rho_eq hm x
  have hn : nxt Y t = N * 3 + rho x := by
    refine hrun.nxt_unique hm ht (by omega) ?_ fun u hu hu' => ?_
    · rw [hYs, hrho]; exact hrun.visit_firstVisit
    · by_cases hc : u < N * 3
      · exact hb u hu hc
      · obtain ⟨k, rfl⟩ : ∃ k, u = N * 3 + k := ⟨u - N * 3, by omega⟩
        rw [hYs]
        exact firstVisit_before Y k (by rw [← hrho]; omega)
  have hlet : ∀ i, Y ((nxt Y)^[i] (N * 3 + rho x)) 0 = letter x i := by
    intro i
    rw [← nxt_iterate_shift, hYs, letter, ← hrho]
    have : (fun t => Y (N * 3 + t)) = Y := funext hYs
    rw [this]
  have h0 := hlet 0
  have h1 := hlet (m - 1)
  have h2 := hrun.shift_rule hm ht
  have h3 := hrun.nxt_eq hm ht
  rw [← hn] at h0 h1
  rw [← Function.iterate_succ_apply, show (m - 1).succ = m by omega, h2] at h1
  simp only [Function.iterate_zero, id_eq] at h0
  rw [h0, hn] at h3
  rw [← h1]
  cases hv : Y (t + 1) 0 <;> simp only [hv, Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true] at h3 ⊢ <;>
    omega

end CutoffRuleCellularAutomatonDriven
