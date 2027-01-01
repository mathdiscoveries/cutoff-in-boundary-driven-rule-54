/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Equilibrium
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Every admissible pair is attained, and the word process

For a row of `m + 1 ≥ 2` cells the map `x ↦ (w(x), ρ(x))` is injective, and its values lie in the set of pairs `(w, r)`
with `r + w_(m-1) ≤ 1 + w_0`. That set has `2 ^ (m + 1)` elements, as many as there are states, so every such pair is
attained. In particular every word is the word of a unique state with `ρ = 0`. The second part of the file treats the
transition probabilities `wordKernel` of the word process: they compose, their rows have sum `1`, and for rates in
`[0, 1]` that are not both `1` the product law of the letters is stationary for them.
-/

@[expose] public section

namespace CutoffRuleCellularAutomatonDriven

variable {m : ℕ}

/-! ## Counting the pairs -/

/-- The pairs `(w, r)` with `r + w_(m-1) ≤ 1 + w_0`, for `m ≥ 1`. -/
def admissible (hm : 1 ≤ m) : Finset ((Fin m → Bool) × ℕ) :=
  Finset.univ.sigma (fun w : Fin m → Bool =>
    Finset.range (2 + (w ⟨0, hm⟩).toNat - (w ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).toNat)) |>.map
    (Equiv.sigmaEquivProd _ _).toEmbedding

theorem mem_admissible (hm : 1 ≤ m) (q : (Fin m → Bool) × ℕ) : q ∈ admissible hm ↔
    q.2 + (q.1 ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).toNat ≤ 1 + (q.1 ⟨0, hm⟩).toNat := by
  have h := (q.1 ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).toNat_le
  rw [admissible, Finset.mem_map_equiv]
  simp only [Equiv.sigmaEquivProd, Equiv.coe_fn_symm_mk, Finset.mem_sigma, Finset.mem_univ, true_and,
    Finset.mem_range]
  omega

theorem sum_letter_perm (i j : Fin m) :
    ∑ w : Fin m → Bool, (w i).toNat = ∑ w : Fin m → Bool, (w j).toNat := by
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool)) fun w => (w i).toNat]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [Equiv.arrowCongr]

theorem card_admissible (hm : 1 ≤ m) : (admissible hm).card = 2 ^ (m + 1) := by
  rw [admissible, Finset.card_map, Finset.card_sigma]
  simp only [Finset.card_range]
  have h1 : ∑ w : Fin m → Bool, (2 + (w ⟨0, hm⟩).toNat - (w ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).toNat) +
      ∑ w : Fin m → Bool, (w ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).toNat =
      ∑ w : Fin m → Bool, 2 + ∑ w : Fin m → Bool, (w ⟨0, hm⟩).toNat := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h := (w ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).toNat_le
    omega
  rw [sum_letter_perm ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩] at h1
  have h2 : ∑ _w : Fin m → Bool, 2 = 2 ^ (m + 1) := by
    simp [pow_succ]
  omega

theorem pair_mem (hm : 1 ≤ m) (x : State (m + 1)) : (word x, rho x) ∈ admissible hm := by
  rw [mem_admissible]
  simp only [word_eq_letter hm]
  exact rho_le hm x

theorem pair_injective (hm : 1 ≤ m) : Function.Injective fun x : State (m + 1) => (word x, rho x) := by
  intro x y h
  have h1 : word x = word y := congrArg Prod.fst h
  refine coordinates_injective hm (congrArg Prod.snd h) fun i hi => ?_
  have := congrFun h1 ⟨i, hi⟩
  rwa [word_eq_letter hm, word_eq_letter hm] at this

theorem exists_state (hm : 1 ≤ m) (q : (Fin m → Bool) × ℕ) (hq : q ∈ admissible hm) :
    ∃ x : State (m + 1), (word x, rho x) = q := by
  have h := Finset.surjOn_of_injOn_of_card_le (s := (Finset.univ : Finset (State (m + 1)))) (t := admissible hm)
    (fun x => (word x, rho x)) (fun x _ => pair_mem hm x) (pair_injective hm).injOn
    (by rw [card_admissible, Finset.card_univ]; simp)
  obtain ⟨x, -, hx⟩ := h hq
  exact ⟨x, hx⟩

theorem exists_section (hm : 1 ≤ m) (W : Fin m → Bool) : ∃ x : State (m + 1), word x = W ∧ rho x = 0 := by
  obtain ⟨x, hx⟩ := exists_state hm (W, 0) ((mem_admissible hm _).2 (by
    have := (W ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).toNat_le
    simp only
    omega))
  exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩

theorem clock_eq (x : State (m + 1)) : clock x = rho x + tailSum (word x) := rfl

theorem rho_le_two (hm : 1 ≤ m) (x : State (m + 1)) : rho x ≤ 2 := by
  have h1 := rho_le hm x
  have h2 := (letter x 0).toNat_le
  omega

theorem exists_clock_zero (hm : 1 ≤ m) : ∃ x : State (m + 1), word x = (fun _ => false) ∧ clock x = 0 := by
  obtain ⟨x, h1, h2⟩ := exists_section hm fun _ => false
  exact ⟨x, h1, by simp [clock_eq, h1, h2, tailSum]⟩

theorem exists_clock_max (hm : 1 ≤ m) : ∃ x : State (m + 1), word x = (fun _ => true) ∧ clock x = m := by
  obtain ⟨x, hx⟩ := exists_state hm (fun _ => true, 1) ((mem_admissible hm _).2 (by simp))
  have h1 : word x = fun _ => true := congrArg Prod.fst hx
  have h2 : rho x = 1 := congrArg Prod.snd hx
  refine ⟨x, h1, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [clock_eq, h1, h2, tailSum, Fin.sum_univ_succ, add_comm]

/-! ## The word process -/

theorem wordKernel_add (a b : ℝ) (J J' : ℕ) (u w : Fin m → Bool) :
    ∑ W, wordKernel a b J u W * wordKernel a b J' W w = wordKernel a b (J + J') u w := by
  have h : ∀ W, wordKernel a b J u W * wordKernel a b J' W w = ∏ i : Fin m,
      ((letterKernel a b ^ ((J + (cyclicIndex J' i).val) / m)) (u (cyclicIndex J (cyclicIndex J' i)))
        (W (cyclicIndex J' i)) * (letterKernel a b ^ ((J' + i.val) / m)) (W (cyclicIndex J' i)) (w i)) := by
    intro W
    rw [Finset.prod_mul_distrib]
    congr 1
    exact (Equiv.prod_comp (Equiv.ofBijective _ (cyclicIndex_bijective J')) fun i =>
      (letterKernel a b ^ ((J + i.val) / m)) (u (cyclicIndex J i)) (W i)).symm
  let e := Equiv.ofBijective _ (cyclicIndex_bijective (m := m) J')
  simp only [h]
  rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool))]
  have h2 : ∀ (W : Fin m → Bool) (i : Fin m), (Equiv.arrowCongr e (Equiv.refl Bool)) W (cyclicIndex J' i) = W i := by
    intro W i
    change W (e.symm (e i)) = W i
    rw [Equiv.symm_apply_apply]
  simp only [h2]
  rw [sum_words fun i v => (letterKernel a b ^ ((J + (cyclicIndex J' i).val) / m))
    (u (cyclicIndex J (cyclicIndex J' i))) v * (letterKernel a b ^ ((J' + i.val) / m)) v (w i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.mul_apply, ← pow_add]
  have hm : 0 < m := i.pos
  have e0 := Nat.div_add_mod (J' + i.val) m
  have e1 : J + J' + i.val = J + (J' + i.val) % m + (J' + i.val) / m * m := by
    rw [mul_comm]; omega
  have e2 : (J + J' + i.val) / m = (J + (J' + i.val) % m) / m + (J' + i.val) / m := by
    rw [e1, Nat.add_mul_div_right _ _ hm]
  have e3 : cyclicIndex J (cyclicIndex J' i) = cyclicIndex (J + J') i := Fin.ext (by
    simp only [cyclicIndex]
    rw [e1, Nat.add_mul_mod_self_right])
  rw [e3, e2]
  rfl

theorem wordKernel_sum (a b : ℝ) (J : ℕ) (u : Fin m → Bool) : ∑ w, wordKernel a b J u w = 1 := by
  unfold wordKernel
  rw [sum_words fun i v => (letterKernel a b ^ ((J + i.val) / m)) (u (cyclicIndex J i)) v]
  exact Finset.prod_eq_one fun i _ => letterKernel_pow_sum _ _ _ _

theorem wordKernel_nonneg {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (J : ℕ)
    (u w : Fin m → Bool) : 0 ≤ wordKernel a b J u w :=
  Finset.prod_nonneg fun _ _ => letterKernel_pow_nonneg ha ha1 hb hb1 _ _ _

theorem eqLaw_eq (a b : ℝ) (y : State (m + 1)) : eqLaw a b y = wordLaw a b (word y) := rfl

theorem wordLaw_nonneg {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (w : Fin m → Bool) : 0 ≤ wordLaw a b w :=
  Finset.prod_nonneg fun _ _ => letterLaw_nonneg ha1 hb1 _

theorem wordLaw_sum {a b : ℝ} (h : a + b - 1 ≠ 1) : ∑ w : Fin m → Bool, wordLaw a b w = 1 := by
  unfold wordLaw
  rw [sum_words fun _ v => letterLaw a b v]
  exact Finset.prod_eq_one fun i _ => by rw [Fintype.sum_bool, letterLaw_sum h]

theorem letterLaw_pow {a b : ℝ} (h : a + b - 1 ≠ 1) (r : ℕ) (w : Bool) :
    ∑ v, letterLaw a b v * (letterKernel a b ^ r) v w = letterLaw a b w := by
  have h3 := letterLaw_sum h
  rw [Fintype.sum_bool, letterKernel_pow h, letterKernel_pow h]
  cases w <;> simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false]
  · linear_combination (letterLaw a b false - (a + b - 1) ^ r * letterLaw a b false) * h3
  · linear_combination (letterLaw a b true - (a + b - 1) ^ r * letterLaw a b true) * h3

/-- The product law is stationary for the word process. -/
theorem wordLaw_stationary {a b : ℝ} (h : a + b - 1 ≠ 1) (J : ℕ) (w : Fin m → Bool) :
    ∑ W, wordLaw a b W * wordKernel a b J W w = wordLaw a b w := by
  let e := Equiv.ofBijective _ (cyclicIndex_bijective (m := m) J)
  have h1 : ∀ W : Fin m → Bool, wordLaw a b W = ∏ i, letterLaw a b (W (cyclicIndex J i)) := fun W =>
    (Equiv.prod_comp e fun i => letterLaw a b (W i)).symm
  have h2 : ∀ (W : Fin m → Bool) (i : Fin m), (Equiv.arrowCongr e (Equiv.refl Bool)) W (cyclicIndex J i) = W i := by
    intro W i
    change W (e.symm (e i)) = W i
    rw [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool))]
  simp only [h1 ((Equiv.arrowCongr e (Equiv.refl Bool)) _), wordKernel, ← Finset.prod_mul_distrib, h2]
  rw [sum_words fun i v => letterLaw a b v * (letterKernel a b ^ ((J + i.val) / m)) v (w i)]
  exact Finset.prod_congr rfl fun i _ => letterLaw_pow h _ _

end CutoffRuleCellularAutomatonDriven
