/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CutoffRuleCellularAutomatonDriven.Coordinates
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# The word process and the exact transition probabilities

`wordKernel a b J u w` is the product over `i` of the entries of `K ^ ⌊(J + i) / m⌋` at `(u_((J + i) mod m), w_i)`: the
probability that the word process goes from `u` to `w` in `J` steps. The formula for the `t`-step transition
probabilities of a row of `m + 1 ≥ 2` cells in the base order is proved by induction on `t`, by looking at the first
step. The clock `c` turns the number of sweeps into the number of steps of the word process.
-/

@[expose] public section

namespace CutoffRuleCellularAutomatonDriven

variable {m : ℕ}

/-! ## The clock -/

/-- The sum of all letters of the word of `x`. -/
def letterSum (x : State (m + 1)) : ℕ := ∑ i ∈ Finset.range m, (letter x i).toNat

theorem clock_add (hm : 1 ≤ m) (x : State (m + 1)) : clock x + (letter x 0).toNat = rho x + letterSum x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h : (∑ i : Fin (k + 1), if i.val = 0 then 0 else (word x i).toNat) =
      ∑ i ∈ Finset.range (k + 1), if i = 0 then 0 else (letter x i).toNat := by
    rw [← Fin.sum_univ_eq_sum_range fun i => if i = 0 then 0 else (letter x i).toNat]
    exact Finset.sum_congr rfl fun i _ => by rw [word_eq_letter hm]
  rw [clock, h, letterSum, Finset.sum_range_succ', Finset.sum_range_succ']
  simp [add_assoc]

theorem clock_step_one (hm : 1 ≤ m) {x : State (m + 1)} (hx : cell x 1 = true) (L : Bool) :
    clock x = clock (sweep (baseOrder m) L x) + 1 := by
  obtain ⟨h1, h2⟩ := step_one hm hx L
  have h3 := clock_add hm x
  have h4 := clock_add hm (sweep (baseOrder m) L x)
  have h5 : letterSum (sweep (baseOrder m) L x) = letterSum x :=
    Finset.sum_congr rfl fun i hi => by rw [h2 i (Finset.mem_range.1 hi)]
  rw [h2 0 (by omega), h5] at h4
  omega

/-- A step from a visit raises the clock by one, whatever bit it leaves in the first cell. This is why the return times
telescope. -/
theorem clock_step_zero (hm : 1 ≤ m) {x : State (m + 1)} (hx : cell x 1 = false) (v : Bool) :
    clock (stepTo v x) = clock x + 1 := by
  obtain ⟨h1, h2, h3⟩ := step_zero hm hx v
  have h4 := clock_add hm x
  have h5 := clock_add hm (stepTo v x)
  rw [(rho_eq_zero_iff hm x).2 hx] at h4
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h6 : letterSum (stepTo v x) = ∑ i ∈ Finset.range k, (letter x (i + 1)).toNat + (!v).toNat := by
    rw [letterSum, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [h2 i (by have := Finset.mem_range.1 hi; omega)]
    · rw [← h3]; rfl
  have h7 : letterSum x = ∑ i ∈ Finset.range k, (letter x (i + 1)).toNat + (letter x 0).toNat :=
    Finset.sum_range_succ' _ _
  rw [h1, h6] at h5
  rw [h7] at h4
  have h8 : v.toNat + (!v).toNat = 1 := by cases v <;> rfl
  omega

theorem clock_le_sum (hm : 1 ≤ m) (x : State (m + 1)) :
    clock x ≤ 1 + ∑ i ∈ Finset.range (m - 1), (letter x i).toNat := by
  have h1 := clock_add hm x
  have h2 := rho_le hm x
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [letterSum, Finset.sum_range_succ] at h1
  rw [Nat.add_sub_cancel] at h2 ⊢
  omega

theorem sum_letters_le (x : State (m + 1)) (a k : ℕ) : ∑ i ∈ Finset.range k, (letter x (a + i)).toNat ≤ k := by
  calc _ ≤ ∑ _i ∈ Finset.range k, 1 := Finset.sum_le_sum fun i _ => (letter x (a + i)).toNat_le
    _ = k := by simp

theorem clock_le (hm : 1 ≤ m) (x : State (m + 1)) : clock x ≤ m := by
  have h1 := clock_le_sum hm x
  have h2 := sum_letters_le x 0 (m - 1)
  simp only [zero_add] at h2
  omega

theorem sum_tail_le_clock (hm : 1 ≤ m) (x : State (m + 1)) {J : ℕ} (hJ : 1 ≤ J) (hJm : J ≤ m) :
    ∑ i ∈ Finset.range (m - J), (letter x (J + i)).toNat ≤ clock x := by
  have h1 := clock_add hm x
  have h2 : letterSum x = ∑ i ∈ Finset.range J, (letter x i).toNat +
      ∑ i ∈ Finset.range (m - J), (letter x (J + i)).toNat := by
    rw [letterSum, ← Finset.sum_range_add, Nat.add_sub_cancel' hJm]
  have h3 : (letter x 0).toNat ≤ ∑ i ∈ Finset.range J, (letter x i).toNat :=
    Finset.single_le_sum (f := fun i => (letter x i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hJ)
  omega

theorem eq_of_word_clock (hm : 1 ≤ m) {x y : State (m + 1)} (hw : word x = word y) (hc : clock x = clock y) :
    x = y := by
  have hl : ∀ i < m, letter x i = letter y i := fun i hi => by
    have := congrFun hw ⟨i, hi⟩
    rwa [word_eq_letter hm, word_eq_letter hm] at this
  refine coordinates_injective hm ?_ hl
  have h1 := clock_add hm x
  have h2 := clock_add hm y
  have h3 : letterSum x = letterSum y := Finset.sum_congr rfl fun i hi => by rw [hl i (Finset.mem_range.1 hi)]
  rw [hl 0 (by omega), h3] at h1
  omega

/-! ## The word process -/

/-- The product in (6): the probability that `J` steps of the word process lead from the word `u` to the word `w`. -/
noncomputable def wordKernel (a b : ℝ) (J : ℕ) (u w : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, (letterKernel a b ^ ((J + i.val) / m)) (u (cyclicIndex J i)) (w i)

theorem cyclicIndex_injective (J : ℕ) : Function.Injective (cyclicIndex (m := m) J) := by
  intro i j hij
  have h : (J + i.val) % m = (J + j.val) % m := congrArg Fin.val hij
  have h' : i.val ≡ j.val [MOD m] := Nat.ModEq.add_left_cancel' J h
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h')

theorem cyclicIndex_bijective (J : ℕ) : Function.Bijective (cyclicIndex (m := m) J) :=
  Finite.injective_iff_bijective.1 (cyclicIndex_injective J)

theorem div_mod_succ {m k : ℕ} (hm : 1 ≤ m) : (k % m + 1 < m → (k + 1) / m = k / m ∧ (k + 1) % m = k % m + 1) ∧
    (k % m = m - 1 → (k + 1) / m = k / m + 1 ∧ (k + 1) % m = 0) := by
  have h := Nat.div_add_mod k m
  constructor
  · intro h1
    exact (Nat.div_mod_unique hm).2 ⟨by omega, h1⟩
  · intro h1
    refine (Nat.div_mod_unique hm).2 ⟨?_, hm⟩
    rw [mul_add]
    omega

/-- One step of the word process: the first letter `u` is dropped and the letter `1 - v` is added at the end, with
probability `K(u, 1 - v)`. -/
theorem wordKernel_succ (hm : 1 ≤ m) (a b : ℝ) (J : ℕ) (u w : Fin m → Bool) (u' : Bool → Fin m → Bool)
    (h1 : ∀ v (i : Fin m) (hi : i.val + 1 < m), u' v i = u ⟨i.val + 1, hi⟩)
    (h2 : ∀ v (i : Fin m), i.val = m - 1 → u' v i = !v) :
    wordKernel a b (J + 1) u w =
      ∑ v : Bool, letterKernel a b (u ⟨0, hm⟩) (!v) * wordKernel a b J (u' v) w := by
  obtain ⟨i₀, hi₀⟩ := (cyclicIndex_bijective (m := m) J).2 ⟨m - 1, by omega⟩
  have hmod : (J + i₀.val) % m = m - 1 := congrArg Fin.val hi₀
  have hother : ∀ v, ∀ i ∈ (Finset.univ.erase i₀ : Finset (Fin m)),
      (letterKernel a b ^ ((J + i.val) / m)) (u' v (cyclicIndex J i)) (w i) =
        (letterKernel a b ^ ((J + 1 + i.val) / m)) (u (cyclicIndex (J + 1) i)) (w i) := by
    intro v i hi
    have hne : (J + i.val) % m ≠ m - 1 := fun hc =>
      (Finset.mem_erase.1 hi).1 (cyclicIndex_injective J (Fin.ext (hc.trans hmod.symm)))
    have hlt : (J + i.val) % m + 1 < m := by have := Nat.mod_lt (J + i.val) hm; omega
    obtain ⟨e1, e2⟩ := (div_mod_succ (k := J + i.val) hm).1 hlt
    rw [h1 v _ hlt]
    have e3 : J + 1 + i.val = J + i.val + 1 := by omega
    have e4 : cyclicIndex (J + 1) i = ⟨(cyclicIndex J i).val + 1, hlt⟩ := Fin.ext (by
      simp only [cyclicIndex]
      rw [e3, e2])
    rw [e4, e3, e1]
  have hfirst : (letterKernel a b ^ ((J + 1 + i₀.val) / m)) (u (cyclicIndex (J + 1) i₀)) (w i₀) =
      ∑ v : Bool, letterKernel a b (u ⟨0, hm⟩) (!v) *
        (letterKernel a b ^ ((J + i₀.val) / m)) (u' v (cyclicIndex J i₀)) (w i₀) := by
    obtain ⟨e1, e2⟩ := (div_mod_succ (k := J + i₀.val) hm).2 hmod
    have e3 : J + 1 + i₀.val = J + i₀.val + 1 := by omega
    have e4 : cyclicIndex (J + 1) i₀ = ⟨0, hm⟩ := Fin.ext (by
      simp only [cyclicIndex]
      rw [e3, e2])
    have e5 : ∀ v, u' v (cyclicIndex J i₀) = !v := fun v => h2 v _ hmod
    rw [e4, e3, e1, pow_succ', Matrix.mul_apply, Fintype.sum_bool, Fintype.sum_bool, e5, e5, add_comm]
    rfl
  unfold wordKernel
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hfirst, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Finset.prod_congr rfl (hother v), mul_assoc]

theorem wordKernel_zero (a b : ℝ) (u w : Fin m → Bool) : wordKernel a b 0 u w = if u = w then 1 else 0 := by
  unfold wordKernel
  have h : ∀ i : Fin m, (letterKernel a b ^ ((0 + i.val) / m)) (u (cyclicIndex 0 i)) (w i) =
      if u i = w i then 1 else 0 := by
    intro i
    have e1 : (0 + i.val) / m = 0 := by rw [zero_add]; exact Nat.div_eq_of_lt i.isLt
    have e2 : cyclicIndex 0 i = i := Fin.ext (by simp only [cyclicIndex, zero_add]; exact Nat.mod_eq_of_lt i.isLt)
    rw [e1, e2, pow_zero, Matrix.one_apply]
  simp only [h]
  split_ifs with huw
  · subst huw; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 huw
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- If `J ≥ 1` steps can lead from the word of `x` to the word of `y`, then `c(y) ≤ c(x) + J`. So for `J ≥ 1` a target
that would need negative time has probability `0`. -/
theorem clock_le_of_wordKernel_ne_zero (hm : 1 ≤ m) (a b : ℝ) {J : ℕ} (hJ : 1 ≤ J) {x y : State (m + 1)}
    (h : wordKernel a b J (word x) (word y) ≠ 0) : clock y ≤ clock x + J := by
  by_cases hJm : m ≤ J
  · have := clock_le hm y
    omega
  push Not at hJm
  have h1 : ∀ i, i < m - J → letter y i = letter x (J + i) := by
    intro i hi
    have hne := Finset.prod_ne_zero_iff.1 h ⟨i, by omega⟩ (Finset.mem_univ _)
    have e1 : (J + i) / m = 0 := Nat.div_eq_of_lt (by omega)
    have e2 : (J + i) % m = J + i := Nat.mod_eq_of_lt (by omega)
    simp only [e1, pow_zero, Matrix.one_apply] at hne
    have h2 : word x (cyclicIndex J ⟨i, by omega⟩) = word y ⟨i, by omega⟩ := by
      by_contra hc
      exact hne (ite_eq_right hc)
    rw [word_eq_letter hm, word_eq_letter hm] at h2
    simp only [cyclicIndex, e2] at h2
    exact h2.symm
  have h2 := clock_le_sum hm y
  have h3 := sum_tail_le_clock hm x hJ hJm.le
  have h4 : ∑ i ∈ Finset.range (m - 1), (letter y i).toNat =
      ∑ i ∈ Finset.range (m - J), (letter y i).toNat + ∑ i ∈ Finset.range (J - 1), (letter y (m - J + i)).toNat := by
    rw [← Finset.sum_range_add]
    congr 2
    omega
  have h5 := sum_letters_le y (m - J) (J - 1)
  have h6 : ∑ i ∈ Finset.range (m - J), (letter y i).toNat =
      ∑ i ∈ Finset.range (m - J), (letter x (J + i)).toNat :=
    Finset.sum_congr rfl fun i hi => by rw [h1 i (Finset.mem_range.1 hi)]
  omega

theorem wordKernel_step (hm : 1 ≤ m) (a b : ℝ) {x : State (m + 1)} (hx : cell x 1 = false) (J : ℕ)
    (w : Fin m → Bool) : wordKernel a b (J + 1) (word x) w =
      ∑ v : Bool, letterKernel a b (x 0) (!v) * wordKernel a b J (word (stepTo v x)) w := by
  have h0 : word x ⟨0, hm⟩ = x 0 := by rw [word_eq_letter hm, letter_zero hm hx, cell_zero]
  rw [← h0]
  refine wordKernel_succ hm a b J _ _ _ (fun v i hi => ?_) fun v i hi => ?_
  · rw [word_eq_letter hm, word_eq_letter hm, (step_zero hm hx v).2.1 _ hi]
  · rw [word_eq_letter hm, hi, (step_zero hm hx v).2.2]

theorem kernel_mul_one {a b : ℝ} {x : State (m + 1)} (hx : cell x 1 = true)
    (B : Matrix (State (m + 1)) (State (m + 1)) ℝ) (y : State (m + 1)) :
    (rateKernel a b (baseOrder m) * B) x y = B (sweep (baseOrder m) false x) y := by
  simp only [Matrix.mul_apply, rateKernel_base_one a b hx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem kernel_mul_zero {a b : ℝ} {x : State (m + 1)} (hx : cell x 1 = false)
    (B : Matrix (State (m + 1)) (State (m + 1)) ℝ) (y : State (m + 1)) :
    (rateKernel a b (baseOrder m) * B) x y = ∑ v : Bool, letterKernel a b (x 0) (!v) * B (stepTo v x) y := by
  simp only [Matrix.mul_apply, rateKernel_base_zero a b hx, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Theorem 1(iii), for all real rates. -/
theorem kernel_pow (hm : 1 ≤ m) (a b : ℝ) (t : ℕ) (x y : State (m + 1)) :
    (∀ J : ℕ, t + clock y = 2 * J + clock x →
      (rateKernel a b (baseOrder m) ^ t) x y = wordKernel a b J (word x) (word y)) ∧
    ((∀ J : ℕ, t + clock y ≠ 2 * J + clock x) → (rateKernel a b (baseOrder m) ^ t) x y = 0) := by
  induction t generalizing x with
  | zero =>
    simp only [zero_add, pow_zero, Matrix.one_apply]
    constructor
    · intro J hJ
      rcases Nat.eq_zero_or_pos J with rfl | hJ0
      · rw [wordKernel_zero]
        have hc : clock x = clock y := by omega
        by_cases hw : word x = word y
        · rw [ite_eq_left hw, ite_eq_left (eq_of_word_clock hm hw hc)]
        · rw [ite_eq_right hw, ite_eq_right fun he => hw (by rw [he])]
      · rw [ite_eq_right fun he => by rw [he] at hJ; omega]
        by_contra hc
        have := clock_le_of_wordKernel_ne_zero hm a b hJ0 (Ne.symm hc)
        omega
    · intro h
      exact ite_eq_right fun he => h 0 (by rw [he]; omega)
  | succ t ih =>
    rw [pow_succ']
    cases hx : cell x 1
    · rw [kernel_mul_zero hx]
      have hz : ∀ v, clock (stepTo v x) = clock x + 1 := clock_step_zero hm hx
      constructor
      · intro J hJ
        match J with
        | 0 =>
          have h0 : ∀ v, (rateKernel a b (baseOrder m) ^ t) (stepTo v x) y = 0 := fun v =>
            (ih (stepTo v x)).2 fun J => by rw [hz]; omega
          simp only [h0, mul_zero, Finset.sum_const_zero]
          rw [wordKernel_zero, ite_eq_right]
          intro hw
          have h1 := clock_add hm x
          have h2 := clock_add hm y
          have hl : ∀ i < m, letter x i = letter y i := fun i hi => by
            have := congrFun hw ⟨i, hi⟩
            rwa [word_eq_letter hm, word_eq_letter hm] at this
          have h3 : letterSum x = letterSum y :=
            Finset.sum_congr rfl fun i hi => by rw [hl i (Finset.mem_range.1 hi)]
          rw [(rho_eq_zero_iff hm x).2 hx, h3, hl 0 (by omega)] at h1
          omega
        | J + 1 =>
          rw [wordKernel_step hm a b hx]
          exact Finset.sum_congr rfl fun v _ => by rw [(ih (stepTo v x)).1 J (by rw [hz]; omega)]
      · intro h
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [(ih (stepTo v x)).2 fun J hJ => h (J + 1) (by rw [hz] at hJ; omega), mul_zero]
    · rw [kernel_mul_one hx]
      have hc := clock_step_one hm hx false
      have hw : word (sweep (baseOrder m) false x) = word x := funext fun i => by
        rw [word_eq_letter hm, word_eq_letter hm, (step_one hm hx false).2 _ i.isLt]
      constructor
      · intro J hJ
        rw [(ih _).1 J (by omega), hw]
      · intro h
        exact (ih _).2 fun J hJ => h J (by omega)

end CutoffRuleCellularAutomatonDriven
