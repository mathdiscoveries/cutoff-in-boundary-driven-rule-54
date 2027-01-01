/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Words
public import CutoffRuleCellularAutomatonDriven.Cutoff

/-!
# One rate equal to 1

Let one of the rates be `1` and the other one be `κ` with `0 < κ < 1`. The stationary law of the letters is a point mass at a
letter `u`, the equilibrium on each parity class is a point mass, and the distance `d_x(t)` in the base order is the
probability of missing that state. Let `y` be the state of equilibrium on the class
occupied at time `t`. For a start `x` whose letters all differ from `u` the distance is one minus an explicit product if
`t + c(y) ≥ c(x)`, and it is `1` if `t + c(y) < c(x)`.
This gives the two exponential bounds and the cutoff at `2 n log n / log (1 / κ)`, for `n = m + 1 ≥ 2` cells.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

/-- The letter `u` with `ϖ_u = 1`: it is `0` if `a = 1`, and `1` if `b = 1`. -/
def IsAbsorbing (a b : ℝ) (u : Bool) : Prop := letterLaw a b u = 1 ∧ letterLaw a b (!u) = 0

theorem exists_absorbing {κ a b : ℝ} (hκ1 : κ < 1) (hab : (a = 1 ∧ b = κ) ∨ (a = κ ∧ b = 1)) :
    a + b - 1 = κ ∧ ∃ u, IsAbsorbing a b u := by
  have h : 1 - κ ≠ 0 := by linarith
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by ring, false, ?_, ?_⟩
    · simp [letterLaw, div_self h]
    · simp [letterLaw]
  · refine ⟨by ring, true, ?_, ?_⟩
    · simp [letterLaw, div_self h]
    · simp [letterLaw]

section

variable {m : ℕ} {a b : ℝ} {u : Bool} (hu : IsAbsorbing a b u) (hne : a + b - 1 ≠ 1)

include hu in
theorem eqLaw_absorbing (y : State (m + 1)) : eqLaw a b y = if word y = (fun _ => u) then 1 else 0 := by
  unfold eqLaw
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => by rw [h]; exact hu.1
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have : word y i = !u := by
      revert hi
      cases word y i <;> cases u <;> simp
    rw [this]
    exact hu.2

theorem absorbing_unique (hm : 1 ≤ m) {y z : State (m + 1)} (hy : word y = fun _ => u) (hz : word z = fun _ => u)
    (h : clock y % 2 = clock z % 2) : y = z := by
  have h1 := (mem_admissible hm _).1 (pair_mem hm y)
  have h2 := (mem_admissible hm _).1 (pair_mem hm z)
  simp only [hy] at h1
  simp only [hz] at h2
  refine eq_of_word_clock hm (hy.trans hz.symm) ?_
  rw [clock_eq, clock_eq, hy, hz] at h ⊢
  omega

theorem exists_absorbing_state (hm : 1 ≤ m) (u : Bool) (s : ℕ) :
    ∃ y : State (m + 1), word y = (fun _ => u) ∧ clock y % 2 = s % 2 := by
  obtain ⟨y₀, h0⟩ := exists_state hm (fun _ => u, 0) ((mem_admissible hm _).2 (by simp only; omega))
  obtain ⟨y₁, h1⟩ := exists_state hm (fun _ => u, 1) ((mem_admissible hm _).2 le_rfl)
  have a0 : word y₀ = fun _ => u := congrArg Prod.fst h0
  have a1 : word y₁ = fun _ => u := congrArg Prod.fst h1
  have b0 : rho y₀ = 0 := congrArg Prod.snd h0
  have b1 : rho y₁ = 1 := congrArg Prod.snd h1
  have c0 : clock y₀ = tailSum (fun _ : Fin m => u) := by rw [clock_eq, a0, b0, zero_add]
  have c1 : clock y₁ = 1 + tailSum (fun _ : Fin m => u) := by rw [clock_eq, a1, b1]
  by_cases h : clock y₀ % 2 = s % 2
  · exact ⟨y₀, a0, h⟩
  · exact ⟨y₁, a1, by omega⟩

include hu hne in
/-- Formula (10). -/
theorem letterKernel_absorbing (r : ℕ) (v : Bool) :
    (letterKernel a b ^ r) v u = if v = u then 1 else 1 - (a + b - 1) ^ r := by
  rw [letterKernel_pow hne, hu.1]
  split_ifs <;> ring

include hu in
/-- The distance from `x` is the probability of missing the single state of equilibrium. -/
theorem startDist_absorbing (hm : 1 ≤ m) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hκ : |a + b - 1| < 1)
    (x y : State (m + 1)) (t : ℕ) (hy : word y = fun _ => u) (hc : clock y % 2 = (clock x + t) % 2) :
    rateStartDist a b (baseOrder m) (Equiv.refl _) x t = 1 - (rateKernel a b (baseOrder m) ^ t) x y := by
  have hP := fun z => rateKernel_pow_nonneg ha ha1 hb hb1 (baseOrder m) t x z
  have h1 : (rateKernel a b (baseOrder m) ^ t) x y ≤ 1 := by
    rw [← rateKernel_pow_sum a b (baseOrder m) t x]
    exact Finset.single_le_sum (fun z _ => hP z) (Finset.mem_univ y)
  rw [startDist_eq_pos hm hκ, Finset.sum_eq_single y]
  · rw [classWeight, ite_eq_left hc, eqLaw_absorbing hu, ite_eq_left hy, max_eq_left (by linarith)]
  · intro z _ hz
    have : classWeight a b (clock x + t) z = 0 := by
      unfold classWeight
      split_ifs with h2
      · rw [eqLaw_absorbing hu, ite_eq_right]
        exact fun h3 => hz (absorbing_unique hm h3 hy (h2.trans hc.symm))
      · rfl
    rw [this]
    exact max_eq_right (by linarith [hP z])
  · exact fun h => absurd (Finset.mem_univ _) h

end

/-- The elementary bound `1 - Π (1 - s_i) ≤ Σ s_i`. -/
theorem one_sub_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, (1 - f i) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h2 := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj)) fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have h3 : ∏ j ∈ s, (1 - f j) ≤ 1 := Finset.prod_le_one₀ (fun j hj => by
      linarith [h1 j (Finset.mem_insert_of_mem hj)]) fun j hj => by linarith [h0 j (Finset.mem_insert_of_mem hj)]
    nlinarith [h0 i (Finset.mem_insert_self i s)]

section

variable {κ a b : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hab : (a = 1 ∧ b = κ) ∨ (a = κ ∧ b = 1))

include hκ0 hκ1 hab

theorem absorbing_range : 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ |a + b - 1| < 1 := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨zero_le_one, le_rfl, hκ0.le, hκ1.le, ?_⟩
    rw [abs_lt]; constructor <;> linarith
  · refine ⟨hκ0.le, hκ1.le, zero_le_one, le_rfl, ?_⟩
    rw [abs_lt]; constructor <;> linarith

/-- The upper bound of Theorem 4. -/
theorem baseDist_absorbing_le {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    baseDist m a b t ≤ m * κ ^ ((t : ℝ) / (2 * m) - 3 / 2) := by
  obtain ⟨ha, ha1, hb, hb1, hκ⟩ := absorbing_range hκ0 hκ1 hab
  obtain ⟨hs, u, hu⟩ := exists_absorbing hκ1 hab
  have hne : a + b - 1 ≠ 1 := by rw [hs]; exact hκ1.ne
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine baseDist_le fun x => ?_
  have hx : (clock x : ℝ) ≤ m := by exact_mod_cast clock_le hm x
  obtain ⟨y, hy, hc⟩ := exists_absorbing_state hm u (clock x + t)
  rw [startDist_absorbing hu hm ha ha1 hb hb1 hκ x y t hy hc]
  by_cases hJ : ∃ J, t + clock y = 2 * J + clock x
  · obtain ⟨J, hJ⟩ := hJ
    have hJ' : (t : ℝ) + clock y = 2 * J + clock x := by exact_mod_cast hJ
    rw [(kernel_pow hm a b t x y).1 J hJ]
    have h1 : ∏ i : Fin m, (1 - κ ^ ((J + i.val) / m)) ≤ wordKernel a b J (word x) (word y) := by
      refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
      · linarith [pow_le_one₀ (n := (J + i.val) / m) hκ0.le hκ1.le]
      · rw [hy, letterKernel_absorbing hu hne, hs]
        split_ifs
        · linarith [pow_pos hκ0 ((J + i.val) / m)]
        · exact le_rfl
    have h2 := one_sub_prod_le Finset.univ (fun i : Fin m => κ ^ ((J + i.val) / m)) (fun i _ => (pow_pos hκ0 _).le)
      fun i _ => pow_le_one₀ hκ0.le hκ1.le
    have h3 : ∀ i : Fin m, κ ^ ((J + i.val) / m) ≤ κ ^ ((t : ℝ) / (2 * m) - 3 / 2) := by
      intro i
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge hκ0 hκ1.le ?_
      have g1 : J < (J + i.val) / m * m + m := (Nat.le_add_right J i.val).trans_lt (Nat.lt_div_mul_add hm)
      have g2 : (J : ℝ) < ((J + i.val) / m : ℕ) * m + m := by
        have := (Nat.cast_lt (α := ℝ)).2 g1
        rwa [Nat.cast_add, Nat.cast_mul] at this
      have g3 : (0 : ℝ) ≤ clock y := Nat.cast_nonneg _
      have g4 : (t : ℝ) / (2 * m) ≤ ((J + i.val) / m : ℕ) + 3 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have h4 : ∑ i : Fin m, κ ^ ((J + i.val) / m) ≤ m * κ ^ ((t : ℝ) / (2 * m) - 3 / 2) := by
      refine (Finset.sum_le_sum fun i _ => h3 i).trans (le_of_eq ?_)
      simp
    linarith
  · rw [(kernel_pow hm a b t x y).2 fun J h => hJ ⟨J, h⟩, sub_zero]
    have h1 : t < m := by
      have := clock_le hm x
      by_contra hcon
      exact hJ ⟨(t + clock y - clock x) / 2, by omega⟩
    have h2 : (t : ℝ) / (2 * m) - 3 / 2 ≤ 0 := by
      have : (t : ℝ) / (2 * m) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (t : ℝ) < m := Nat.cast_lt.2 h1
        linarith
      linarith
    have h3 : 1 ≤ κ ^ ((t : ℝ) / (2 * m) - 3 / 2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ0 hκ1.le h2
    have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith

omit hκ0 in
/-- Formula (11). -/
theorem startDist_absorbing_product {m : ℕ} (hκ0 : 0 < κ) (hm : 1 ≤ m) {u : Bool} (hu : IsAbsorbing a b u)
    {x y : State (m + 1)} (hy : word y = fun _ => u) {t J : ℕ} (hJ : t + clock y = 2 * J + clock x) :
    rateStartDist a b (baseOrder m) (Equiv.refl _) x t =
      1 - ∏ i : Fin m, if word x (cyclicIndex J i) = u then 1 else 1 - κ ^ ((J + i.val) / m) := by
  obtain ⟨ha, ha1, hb, hb1, hκ⟩ := absorbing_range hκ0 hκ1 hab
  have hs := (exists_absorbing hκ1 hab).1
  have hne : a + b - 1 ≠ 1 := by rw [hs]; exact hκ1.ne
  rw [startDist_absorbing hu hm ha ha1 hb hb1 hκ x y t hy (by omega), (kernel_pow hm a b t x y).1 J hJ]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hy, letterKernel_absorbing hu hne, hs]

omit hκ0 in
/-- The case `J < 0` before formula (11). -/
theorem startDist_absorbing_early {m : ℕ} (hκ0 : 0 < κ) (hm : 1 ≤ m) {u : Bool} (hu : IsAbsorbing a b u)
    {x y : State (m + 1)} (hy : word y = fun _ => u) {t : ℕ} (hc : clock y % 2 = (clock x + t) % 2)
    (h : t + clock y < clock x) : rateStartDist a b (baseOrder m) (Equiv.refl _) x t = 1 := by
  obtain ⟨ha, ha1, hb, hb1, hκ⟩ := absorbing_range hκ0 hκ1 hab
  rw [startDist_absorbing hu hm ha ha1 hb hb1 hκ x y t hy hc,
    (kernel_pow hm a b t x y).2 fun J hJ => by omega, sub_zero]

omit hκ0 in
/-- Formula (11) for a start whose letters all differ from the absorbing letter. -/
theorem startDist_all_wrong {m : ℕ} (hκ0 : 0 < κ) (hm : 1 ≤ m) {u : Bool} (hu : IsAbsorbing a b u) {x y : State (m + 1)}
    (hx : word x = fun _ => !u) (hy : word y = fun _ => u) {t J : ℕ} (hJ : t + clock y = 2 * J + clock x) :
    (rateKernel a b (baseOrder m) ^ t) x y = ∏ i : Fin m, (1 - κ ^ ((J + i.val) / m)) ∧
      rateStartDist a b (baseOrder m) (Equiv.refl _) x t = 1 - ∏ i : Fin m, (1 - κ ^ ((J + i.val) / m)) := by
  obtain ⟨ha, ha1, hb, hb1, hκ⟩ := absorbing_range hκ0 hκ1 hab
  have hs := (exists_absorbing hκ1 hab).1
  have hne : a + b - 1 ≠ 1 := by rw [hs]; exact hκ1.ne
  have h1 : (rateKernel a b (baseOrder m) ^ t) x y = ∏ i : Fin m, (1 - κ ^ ((J + i.val) / m)) := by
    rw [(kernel_pow hm a b t x y).1 J hJ]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hx, hy, letterKernel_absorbing hu hne, hs, ite_eq_right (by cases u <;> simp)]
  refine ⟨h1, ?_⟩
  rw [startDist_absorbing hu hm ha ha1 hb hb1 hκ x y t hy (by omega), h1]

/-- The lower bound of Theorem 4, for every start whose letters all differ from the absorbing letter. -/
theorem le_startDist_absorbing {m : ℕ} (hm : 1 ≤ m) {u : Bool} (hu : IsAbsorbing a b u) {x : State (m + 1)}
    (hx : word x = fun _ => !u) (t : ℕ) :
    1 - Real.exp (-((m : ℝ) * κ ^ ((t : ℝ) / (2 * m) + 3 / 2))) ≤
      rateStartDist a b (baseOrder m) (Equiv.refl _) x t := by
  obtain ⟨ha, ha1, hb, hb1, hκ⟩ := absorbing_range hκ0 hκ1 hab
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨y, hy, hc⟩ := exists_absorbing_state hm u (clock x + t)
  by_cases hJ : ∃ J, t + clock y = 2 * J + clock x
  · obtain ⟨J, hJ⟩ := hJ
    rw [(startDist_all_wrong hκ1 hab hκ0 hm hu hx hy hJ).2]
    refine sub_le_sub_left ?_ 1
    have hJ' : (t : ℝ) + clock y = 2 * J + clock x := by exact_mod_cast hJ
    have h3 : ∀ i : Fin m, κ ^ ((t : ℝ) / (2 * m) + 3 / 2) ≤ κ ^ ((J + i.val) / m) := by
      intro i
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge hκ0 hκ1.le ?_
      have g1 : (((J + i.val) / m : ℕ) : ℝ) ≤ ((J + i.val : ℕ) : ℝ) / m := Nat.cast_div_le
      have g2 : ((J + i.val : ℕ) : ℝ) ≤ J + m := by
        push_cast
        have : (i.val : ℝ) ≤ m := Nat.cast_le.2 i.isLt.le
        linarith
      have g3 : (0 : ℝ) ≤ clock x := Nat.cast_nonneg _
      have g4 : (clock y : ℝ) ≤ m := by exact_mod_cast clock_le hm y
      refine g1.trans ?_
      rw [div_le_iff₀ hm0]
      have g5 : ((t : ℝ) / (2 * m) + 3 / 2) * m = t / 2 + 3 / 2 * m := by field_simp
      rw [g5]
      linarith
    calc _ ≤ ∏ _i : Fin m, Real.exp (-κ ^ ((t : ℝ) / (2 * m) + 3 / 2)) := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
          · linarith [pow_le_one₀ (n := (J + i.val) / m) hκ0.le hκ1.le]
          · linarith [h3 i, Real.add_one_le_exp (-κ ^ ((t : ℝ) / (2 * m) + 3 / 2))]
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1
          ring
  · rw [startDist_absorbing hu hm ha ha1 hb hb1 hκ x y t hy hc, (kernel_pow hm a b t x y).2 fun J h => hJ ⟨J, h⟩]
    exact sub_le_sub_left (Real.exp_pos _).le 1

/-- The lower bound of Theorem 4. -/
theorem le_baseDist_absorbing {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    1 - Real.exp (-((m : ℝ) * κ ^ ((t : ℝ) / (2 * m) + 3 / 2))) ≤ baseDist m a b t := by
  obtain ⟨-, u, hu⟩ := exists_absorbing hκ1 hab
  obtain ⟨x, hx, -⟩ := exists_section hm fun _ : Fin m => !u
  exact (le_startDist_absorbing hκ0 hκ1 hab hm hu hx t).trans (startDist_le_baseDist a b x t)

/-- The cutoff of Theorem 4 for the base order. -/
theorem baseDist_absorbing_window {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ,
    IsLeast {t : ℕ | baseDist m a b t ≤ ε} T ∧
      |(T : ℝ) - 2 * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) / Real.log (1 / κ)| ≤
        C * ((m + 1 : ℕ) : ℝ) := by
  obtain ⟨ha, ha1, hb, hb1, hκ⟩ := absorbing_range hκ0 hκ1 hab
  have habs : |κ| = κ := abs_of_pos hκ0
  have hκ1' : |κ| < 1 := by rwa [habs]
  have hl : 0 < Real.log (1 / κ) := by have := log_inv_pos hκ0.ne' hκ1'; rwa [habs] at this
  have t1 : Tendsto (fun θ : ℝ => κ ^ (θ / 2 - 3 / 2)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hκ1).comp
      (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const two_pos))
  have t2 : Tendsto (fun θ : ℝ => Real.exp (-κ ^ (-(θ / 2 - 3 / 2)))) atTop (𝓝 0) := by
    have := tendsto_rpow_neg hκ0.ne' hκ1'
    rw [habs] at this
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (this.comp (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const two_pos)))
  obtain ⟨θ, hθ0, hθ1, hθ2⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((t1.eventually_lt_const hε).and
    (t2.eventually_lt_const (show 0 < 1 - ε by linarith)))).exists
  have htime := fun {m : ℕ} (hm : 1 ≤ m) (e : ℝ) => rpow_time hκ0.ne' hκ1' hm e
  simp only [habs] at htime
  have hW : ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ, IsLeast {t : ℕ | baseDist m a b t ≤ ε} T ∧
      |(T : ℝ) - ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) / (Real.log (1 / κ) / 2)| ≤ C * ((m + 1 : ℕ) : ℝ) := by
    refine window_of_bounds (by positivity) hθ0 (fun m t => baseDist m a b t)
      (fun m hm => exists_baseDist_le hm ha ha1 hb hb1 hκ hε) 1 (fun m _ hm t ht => ?_) fun m _ hm t ht => ?_
    · have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
      refine (baseDist_absorbing_le hκ0 hκ1 hab hm t).trans (le_trans ?_ hθ1.le)
      rw [← htime hm (θ / 2 - 3 / 2)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hκ0 hκ1.le ?_) hm0.le
      have : Real.log m / Real.log (1 / κ) + θ / 2 ≤ (t : ℝ) / (2 * m) := by
        rw [le_div_iff₀ (by positivity)]
        calc _ = m * Real.log m / (Real.log (1 / κ) / 2) + θ * m := by field_simp
          _ ≤ t := ht
      linarith
    · have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
      refine lt_of_lt_of_le ?_ (le_baseDist_absorbing hκ0 hκ1 hab hm t)
      have h1 : κ ^ (-(θ / 2 - 3 / 2)) ≤ (m : ℝ) * κ ^ ((t : ℝ) / (2 * m) + 3 / 2) := by
        rw [← htime hm (-(θ / 2 - 3 / 2))]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hκ0 hκ1.le ?_) hm0.le
        have : (t : ℝ) / (2 * m) ≤ Real.log m / Real.log (1 / κ) - θ / 2 := by
          rw [div_le_iff₀ (by positivity)]
          calc (t : ℝ) ≤ m * Real.log m / (Real.log (1 / κ) / 2) - θ * m := ht
            _ = _ := by field_simp
        linarith
      have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
      linarith
  obtain ⟨C, hC⟩ := hW
  refine ⟨C, fun m hm => ?_⟩
  obtain ⟨T, h1, h2⟩ := hC m hm
  refine ⟨T, h1, ?_⟩
  have e : ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) / (Real.log (1 / κ) / 2) =
      2 * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) / Real.log (1 / κ) := by field_simp
  rwa [e] at h2

end

end CutoffRuleCellularAutomatonDriven
