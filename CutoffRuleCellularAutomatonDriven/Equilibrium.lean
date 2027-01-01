/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CutoffRuleCellularAutomatonDriven.Conjugacy
public import CutoffRuleCellularAutomatonDriven.Letters
public import CutoffRuleCellularAutomatonDriven.Transition

/-!
# Equilibrium

For a row of `m + 1 ≥ 2` cells in the base order and rates `a, b ∈ [0, 1]` with `(a, b) ∉ {(0, 0), (1, 1)}`, fix a start
`x` and `e ∈ {0, 1}`. As `k → ∞`, the transition probabilities from `x` after `2 k + e` sweeps converge to the weights
`ν` restricted to the parity class of the states `y` with `clock y ≡ clock x + e` modulo `2`. So the weights `ν` form a
probability law on each class, and a step in the base order takes the law on one class to the law on the other one. The
distance to equilibrium does not increase with time. For `a = b = 0`, the uniform class laws also alternate and the
distance is nonincreasing, by the bijectivity of the sweep with left bit zero.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

variable {m : ℕ}

/-! ## The transition matrices are stochastic -/

theorem flipRate_mem {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (x : State n)
    (i : Fin n) : 0 ≤ flipRate a b x i ∧ flipRate a b x i ≤ 1 := by
  unfold flipRate
  split_ifs <;> constructor <;> first | assumption | norm_num

theorem listKernel_nonneg {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (l : List (Fin n))
    (x y : State n) : 0 ≤ listKernel a b l x y := by
  induction l generalizing x with
  | nil => rw [listKernel_nil]; split_ifs <;> norm_num
  | cons i l ih =>
    obtain ⟨h0, h1⟩ := flipRate_mem ha ha1 hb hb1 x i
    rw [listKernel_cons, siteKernel_mul]
    exact add_nonneg (mul_nonneg h0 (ih _)) (mul_nonneg (by linarith) (ih _))

theorem listKernel_sum {n : ℕ} (a b : ℝ) (l : List (Fin n)) (x : State n) : ∑ y, listKernel a b l x y = 1 := by
  induction l generalizing x with
  | nil => simp [listKernel_nil]
  | cons i l ih =>
    simp only [listKernel_cons, siteKernel_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    ring

theorem rateKernel_nonneg {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (σ : Equiv.Perm (Fin n)) (x y : State n) : 0 ≤ rateKernel a b σ x y := by
  rw [rateKernel_eq_listKernel]; exact listKernel_nonneg ha ha1 hb hb1 _ _ _

theorem rateKernel_sum {n : ℕ} (a b : ℝ) (σ : Equiv.Perm (Fin n)) (x : State n) : ∑ y, rateKernel a b σ x y = 1 := by
  rw [rateKernel_eq_listKernel]; exact listKernel_sum _ _ _ _

theorem rateKernel_pow_nonneg {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (σ : Equiv.Perm (Fin n)) (t : ℕ) (x y : State n) : 0 ≤ (rateKernel a b σ ^ t) x y := by
  induction t generalizing x with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (rateKernel_nonneg ha ha1 hb hb1 _ _ _) (ih z)

theorem rateKernel_pow_sum {n : ℕ} (a b : ℝ) (σ : Equiv.Perm (Fin n)) (t : ℕ) (x : State n) :
    ∑ y, (rateKernel a b σ ^ t) x y = 1 := by
  induction t generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih, mul_one]
    exact rateKernel_sum a b σ x

/-! ## Parity of the clock -/

theorem kernel_pow_parity (hm : 1 ≤ m) {a b : ℝ} {t : ℕ} {x y : State (m + 1)}
    (h : (rateKernel a b (baseOrder m) ^ t) x y ≠ 0) : clock y % 2 = (clock x + t) % 2 := by
  by_contra hc
  exact h ((kernel_pow hm a b t x y).2 fun J hJ => hc (by omega))

/-! ## The law `ν` on a class -/

/-- The weights `ν` on the states whose clock has the parity of `s`, and `0` on the other states. -/
noncomputable def classWeight (a b : ℝ) (s : ℕ) (y : State (m + 1)) : ℝ :=
  if clock y % 2 = s % 2 then eqLaw a b y else 0

theorem arrivalLaw_refl (a b : ℝ) (x : State (m + 1)) (t : ℕ) :
    arrivalLaw a b (Equiv.refl _) x t = classWeight a b (clock x + t) := rfl

theorem eqLaw_nonneg {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (y : State (m + 1)) : 0 ≤ eqLaw a b y :=
  Finset.prod_nonneg fun _ _ => letterLaw_nonneg ha1 hb1 _

theorem classWeight_nonneg {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (s : ℕ) (y : State (m + 1)) :
    0 ≤ classWeight a b s y := by
  unfold classWeight
  split_ifs
  · exact eqLaw_nonneg ha1 hb1 y
  · exact le_rfl

theorem tendsto_letter_moving {a b : ℝ} (hκ : |a + b - 1| < 1) (u : ℕ → Bool) (w : Bool) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) : Tendsto (fun J => (letterKernel a b ^ r J) (u J) w) atTop (𝓝 (letterLaw a b w)) := by
  have h : ∀ v, Tendsto (fun J => (letterKernel a b ^ r J) v w) atTop (𝓝 (letterLaw a b w)) := fun v =>
    (tendsto_letterKernel_pow hκ v w).comp hr
  intro s hs
  have e1 : ∀ᶠ J in atTop, (letterKernel a b ^ r J) true w ∈ s := h true hs
  have e2 : ∀ᶠ J in atTop, (letterKernel a b ^ r J) false w ∈ s := h false hs
  refine (e1.and e2).mono fun J ⟨h1, h2⟩ => ?_
  have h3 : ∀ v, (letterKernel a b ^ r J) v w ∈ s := fun v => by
    cases v
    · exact h2
    · exact h1
  exact h3 (u J)

theorem tendsto_wordKernel (hm : 1 ≤ m) {a b : ℝ} (hκ : |a + b - 1| < 1) (u w : Fin m → Bool) :
    Tendsto (fun J => wordKernel a b J u w) atTop (𝓝 (∏ i, letterLaw a b (w i))) := by
  have hr : ∀ i : Fin m, Tendsto (fun J => (J + i.val) / m) atTop atTop := fun i => by
    have h0 : Tendsto (fun J : ℕ => J / m) atTop atTop := Nat.tendsto_div_const_atTop (Nat.one_le_iff_ne_zero.1 hm)
    exact tendsto_atTop_mono (fun J => Nat.div_le_div_right (Nat.le_add_right J i.val)) h0
  have h : ∀ i : Fin m, Tendsto (fun J => (letterKernel a b ^ ((J + i.val) / m)) (u (cyclicIndex J i)) (w i)) atTop
      (𝓝 (letterLaw a b (w i))) := fun i => tendsto_letter_moving hκ (fun J => u (cyclicIndex J i)) (w i) (hr i)
  have h' := tendsto_finsetProd Finset.univ fun i _ => h i
  exact h'

/-- The transition probabilities converge along the times of one parity. -/
theorem tendsto_kernel_pow (hm : 1 ≤ m) {a b : ℝ} (hκ : |a + b - 1| < 1) (x y : State (m + 1)) (e : ℕ) :
    Tendsto (fun k => (rateKernel a b (baseOrder m) ^ (2 * k + e)) x y) atTop
      (𝓝 (classWeight a b (clock x + e) y)) := by
  by_cases hp : clock y % 2 = (clock x + e) % 2
  · rw [classWeight, ite_eq_left hp]
    have hJ : Tendsto (fun k => (2 * k + e + clock y - clock x) / 2) atTop atTop := by
      refine tendsto_atTop_mono (f := fun k => k - clock x) (fun k => ?_) (tendsto_sub_atTop_nat _)
      change k - clock x ≤ (2 * k + e + clock y - clock x) / 2
      omega
    refine ((tendsto_wordKernel hm hκ (word x) (word y)).comp hJ).congr' ?_
    filter_upwards [eventually_ge_atTop (clock x)] with k hk
    have hk' : 2 * k + e + clock y = 2 * ((2 * k + e + clock y - clock x) / 2) + clock x := by omega
    exact ((kernel_pow hm a b _ x y).1 _ hk').symm
  · rw [classWeight, ite_eq_right hp]
    refine tendsto_const_nhds.congr fun k => ?_
    exact ((kernel_pow hm a b _ x y).2 fun J hJ => hp (by omega)).symm

theorem classWeight_congr {a b : ℝ} {s s' : ℕ} (h : s % 2 = s' % 2) :
    classWeight (m := m) a b s = classWeight a b s' := by
  unfold classWeight; rw [h]

theorem sum_classWeight (hm : 1 ≤ m) {a b : ℝ} (hκ : |a + b - 1| < 1) (s : ℕ) :
    ∑ y : State (m + 1), classWeight a b s y = 1 := by
  let x : State (m + 1) := fun _ => false
  have h : ∀ y, Tendsto (fun k => (rateKernel a b (baseOrder m) ^ (2 * k + (s + clock x))) x y) atTop
      (𝓝 (classWeight a b s y)) := fun y => by
    have := tendsto_kernel_pow hm hκ x y (s + clock x)
    rwa [classWeight_congr (s' := s) (by omega)] at this
  have h2 := tendsto_finsetSum Finset.univ fun y _ => h y
  simp only [rateKernel_pow_sum] at h2
  exact tendsto_nhds_unique h2 tendsto_const_nhds

/-- Formula (7). -/
theorem classWeight_step (hm : 1 ≤ m) {a b : ℝ} (hκ : |a + b - 1| < 1) (s : ℕ) (z : State (m + 1)) :
    ∑ y, classWeight a b s y * rateKernel a b (baseOrder m) y z = classWeight a b (s + 1) z := by
  let x : State (m + 1) := fun _ => false
  have h : ∀ e y, Tendsto (fun k => (rateKernel a b (baseOrder m) ^ (2 * k + (e + clock x))) x y) atTop
      (𝓝 (classWeight a b e y)) := fun e y => by
    have := tendsto_kernel_pow hm hκ x y (e + clock x)
    rwa [classWeight_congr (s' := e) (by omega)] at this
  have h1 := h (s + 1) z
  have h2 := tendsto_finsetSum Finset.univ fun y _ => (h s y).mul_const (rateKernel a b (baseOrder m) y z)
  refine tendsto_nhds_unique (h2.congr fun k => ?_) h1
  rw [← Matrix.mul_apply, ← pow_succ, show 2 * k + (s + clock x) + 1 = 2 * k + (s + 1 + clock x) by omega]

theorem classWeight_pow (hm : 1 ≤ m) {a b : ℝ} (hκ : |a + b - 1| < 1) (s t : ℕ) (z : State (m + 1)) :
    ∑ y, classWeight a b s y * (rateKernel a b (baseOrder m) ^ t) y z = classWeight a b (s + t) z := by
  induction t generalizing z with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, ih]
    exact classWeight_step hm hκ _ z

theorem eqLaw_eq_add (a b : ℝ) (y : State (m + 1)) : eqLaw a b y = classWeight a b 0 y + classWeight a b 1 y := by
  unfold classWeight
  rcases Nat.mod_two_eq_zero_or_one (clock y) with h | h <;> simp [h]

theorem eqLaw_vecMul (hm : 1 ≤ m) {a b : ℝ} (hκ : |a + b - 1| < 1) :
    Matrix.vecMul (fun y : State (m + 1) => eqLaw a b y) (rateKernel a b (baseOrder m)) = fun y => eqLaw a b y := by
  funext z
  rw [Matrix.vecMul, dotProduct]
  simp only [eqLaw_eq_add, add_mul, Finset.sum_add_distrib, classWeight_step hm hκ]
  rw [classWeight_congr (s := 1 + 1) (s' := 0) rfl, add_comm]

theorem eqLaw_equal {a : ℝ} (ha1 : a ≠ 1) (y : State (m + 1)) : eqLaw a a y = (1 / 2 : ℝ) ^ m := by
  have h : ∀ w, letterLaw a a w = 1 / 2 := by
    intro w
    have h1 : 1 - (a + a - 1) ≠ 0 := fun hc => ha1 (by linarith)
    have h2 : (1 - a) / (1 - (a + a - 1)) = 1 / 2 := by rw [div_eq_div_iff h1 two_ne_zero]; ring
    cases w <;> simp only [letterLaw, ite_true, Bool.false_eq_true, ite_false, h2]
  simp [eqLaw, h]

/-! ## Equal rates at zero -/

/-- Transfer normalization from the fair-bit chain, avoiding any convergence assumption at zero. -/
theorem sum_classWeight_zero (hm : 1 ≤ m) (s : ℕ) :
    ∑ y : State (m + 1), classWeight 0 0 s y = 1 := by
  have h := sum_classWeight (a := 1 / 2) (b := 1 / 2) hm (by norm_num) s
  simp only [classWeight, eqLaw_equal (a := 1 / 2) (by norm_num), eqLaw_equal zero_ne_one] at h ⊢
  exact h

theorem card_clock_class (hm : 1 ≤ m) (s : ℕ) :
    (Finset.univ.filter fun y : State (m + 1) => clock y % 2 = s % 2).card = 2 ^ m := by
  have h := sum_classWeight_zero hm s
  simp only [classWeight, eqLaw_equal zero_ne_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    one_div, inv_pow, ← div_eq_mul_inv] at h
  have h' := (div_eq_one_iff_eq (by positivity : (2 : ℝ) ^ m ≠ 0)).mp h
  exact_mod_cast h'

/-- Formula (7) follows by evaluating the sum at the unique preimage under the deterministic sweep. -/
theorem classWeight_step_zero (hm : 1 ≤ m) (s : ℕ) (z : State (m + 1)) :
    ∑ y, classWeight 0 0 s y * rateKernel 0 0 (baseOrder m) y z = classWeight 0 0 (s + 1) z := by
  have hbij := sweep_bijective (baseOrder m) false
  obtain ⟨x, rfl⟩ := hbij.surjective z
  have hp : clock (sweep (baseOrder m) false x) % 2 = (clock x + 1) % 2 := by
    apply kernel_pow_parity hm (a := 0) (b := 0) (t := 1)
    simp [rateKernel_random, bitKernel]
  have hpar : clock (sweep (baseOrder m) false x) % 2 = (s + 1) % 2 ↔ clock x % 2 = s % 2 := by omega
  have hk (y : State (m + 1)) :
      rateKernel 0 0 (baseOrder m) y (sweep (baseOrder m) false x) = if y = x then 1 else 0 := by
    simp [rateKernel_random, bitKernel, hbij.injective.eq_iff]
  simp only [hk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [classWeight, eqLaw_equal zero_ne_one, hpar]

theorem eqLaw_vecMul_zero (hm : 1 ≤ m) :
    Matrix.vecMul (fun y : State (m + 1) => eqLaw 0 0 y) (rateKernel 0 0 (baseOrder m)) = fun y => eqLaw 0 0 y := by
  funext z
  rw [Matrix.vecMul, dotProduct]
  simp only [eqLaw_eq_add, add_mul, Finset.sum_add_distrib, classWeight_step_zero hm]
  rw [classWeight_congr (s := 1 + 1) (s' := 0) rfl, add_comm]

/-! ## Distances -/

theorem startDist_base (a b : ℝ) (x : State (m + 1)) (t : ℕ) :
    rateStartDist a b (baseOrder m) (Equiv.refl _) x t =
      1 / 2 * ∑ y, |(rateKernel a b (baseOrder m) ^ t) x y - classWeight a b (clock x + t) y| := rfl

theorem rateStartDist_relabel {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {σ : Equiv.Perm (Fin (m + 1))} {h : Equiv.Perm (State (m + 1))} (hh : IsRelabelling σ h) (t : ℕ)
    (x : State (m + 1)) :
    rateStartDist a b σ h x t = rateStartDist a b (baseOrder m) (Equiv.refl _) (h x) t := by
  unfold rateStartDist
  congr 1
  rw [← Equiv.sum_comp h fun y => |(rateKernel a b (baseOrder m) ^ t) (h x) y -
    arrivalLaw a b (Equiv.refl _) (h x) t y|]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [rateKernel_pow_relabel hh ha ha1 hb hb1]
  rfl

theorem rateWorstDist_relabel {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {σ : Equiv.Perm (Fin (m + 1))} {h : Equiv.Perm (State (m + 1))} (hh : IsRelabelling σ h) (t : ℕ) :
    rateWorstDist a b σ h t = rateWorstDist a b (baseOrder m) (Equiv.refl _) t := by
  unfold rateWorstDist
  simp only [rateStartDist_relabel ha ha1 hb hb1 hh]
  exact h.surjective.iSup_comp (g := fun x => rateStartDist a b (baseOrder m) (Equiv.refl _) x t)

/-- The distance `d_n(t)` in the base order. -/
noncomputable def baseDist (m : ℕ) (a b : ℝ) (t : ℕ) : ℝ := rateWorstDist a b (baseOrder m) (Equiv.refl _) t

theorem startDist_le_baseDist (a b : ℝ) (x : State (m + 1)) (t : ℕ) :
    rateStartDist a b (baseOrder m) (Equiv.refl _) x t ≤ baseDist m a b t :=
  le_ciSup (f := fun x => rateStartDist a b (baseOrder m) (Equiv.refl _) x t) (Set.finite_range _).bddAbove x

theorem baseDist_le {a b : ℝ} {t : ℕ} {c : ℝ}
    (h : ∀ x : State (m + 1), rateStartDist a b (baseOrder m) (Equiv.refl _) x t ≤ c) : baseDist m a b t ≤ c :=
  ciSup_le h

theorem startDist_nonneg (a b : ℝ) (σ : Equiv.Perm (Fin (m + 1))) (h : Equiv.Perm (State (m + 1)))
    (x : State (m + 1)) (t : ℕ) : 0 ≤ rateStartDist a b σ h x t :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem startDist_antitone (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h11 : ¬ (a = 1 ∧ b = 1)) (x : State (m + 1)) :
    Antitone fun t => rateStartDist a b (baseOrder m) (Equiv.refl _) x t := by
  have hstep : ∀ (s : ℕ) (z : State (m + 1)),
      ∑ y, classWeight a b s y * rateKernel a b (baseOrder m) y z = classWeight a b (s + 1) z := by
    by_cases hz : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hz
      exact classWeight_step_zero hm
    · exact classWeight_step hm (abs_kappa_lt_one ha ha1 hb hb1 hz h11)
  refine antitone_nat_of_succ_le fun t => ?_
  rw [startDist_base, startDist_base]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ z, |(rateKernel a b (baseOrder m) ^ (t + 1)) x z - classWeight a b (clock x + (t + 1)) z|
      = ∑ z, |∑ y, ((rateKernel a b (baseOrder m) ^ t) x y - classWeight a b (clock x + t) y) *
          rateKernel a b (baseOrder m) y z| := by
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← Matrix.mul_apply, ← pow_succ, hstep, add_assoc]
    _ ≤ ∑ z, ∑ y, |(rateKernel a b (baseOrder m) ^ t) x y - classWeight a b (clock x + t) y| *
          rateKernel a b (baseOrder m) y z := by
        refine Finset.sum_le_sum fun z _ => (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (rateKernel_nonneg ha ha1 hb hb1 _ y z)]
    _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, rateKernel_sum, mul_one]

theorem baseDist_antitone (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h11 : ¬ (a = 1 ∧ b = 1)) : Antitone (baseDist m a b) := fun s _ hst =>
  baseDist_le fun x => (startDist_antitone hm ha ha1 hb hb1 h11 x hst).trans (startDist_le_baseDist a b x s)

/-- Half of the sum of the absolute differences of two laws is the sum of the positive parts. -/
theorem half_sum_abs {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∑ i, f i = ∑ i, g i) :
    1 / 2 * ∑ i, |f i - g i| = ∑ i, max (g i - f i) 0 := by
  have h1 : ∀ i, |f i - g i| = 2 * max (g i - f i) 0 + (f i - g i) := by
    intro i
    rcases le_total (f i) (g i) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, h, sub_self, add_zero, ← Finset.mul_sum]
  ring

theorem startDist_eq_pos (hm : 1 ≤ m) {a b : ℝ} (hκ : |a + b - 1| < 1) (x : State (m + 1)) (t : ℕ) :
    rateStartDist a b (baseOrder m) (Equiv.refl _) x t =
      ∑ y, max (classWeight a b (clock x + t) y - (rateKernel a b (baseOrder m) ^ t) x y) 0 := by
  rw [startDist_base]
  exact half_sum_abs (by rw [rateKernel_pow_sum, sum_classWeight hm hκ])

theorem startDist_le_one (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hκ : |a + b - 1| < 1) (x : State (m + 1)) (t : ℕ) :
    rateStartDist a b (baseOrder m) (Equiv.refl _) x t ≤ 1 := by
  rw [startDist_eq_pos hm hκ, ← sum_classWeight hm hκ (clock x + t)]
  refine Finset.sum_le_sum fun y _ => max_le ?_ (classWeight_nonneg ha1 hb1 _ y)
  linarith [rateKernel_pow_nonneg ha ha1 hb hb1 (baseOrder m) t x y]

theorem tendsto_startDist (hm : 1 ≤ m) {a b : ℝ} (hκ : |a + b - 1| < 1) (x : State (m + 1)) :
    Tendsto (fun k => rateStartDist a b (baseOrder m) (Equiv.refl _) x (2 * k)) atTop (𝓝 0) := by
  have h : ∀ y, Tendsto (fun k => |(rateKernel a b (baseOrder m) ^ (2 * k)) x y -
      classWeight a b (clock x + 2 * k) y|) atTop (𝓝 0) := by
    intro y
    have h1 := (tendsto_kernel_pow hm hκ x y 0).sub_const (classWeight a b (clock x + 0) y)
    rw [sub_self] at h1
    refine (abs_zero (α := ℝ) ▸ h1.abs).congr fun k => ?_
    rw [classWeight_congr (s := clock x + 2 * k) (s' := clock x + 0) (by omega)]
    rfl
  have h2 := (tendsto_finsetSum Finset.univ fun y _ => h y).const_mul (1 / 2 : ℝ)
  simp only [Finset.sum_const_zero, mul_zero] at h2
  exact h2

/-- The distance to equilibrium falls below every positive number, so the mixing times are finite. -/
theorem exists_baseDist_le (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hκ : |a + b - 1| < 1) {ε : ℝ} (hε : 0 < ε) : ∃ t, baseDist m a b t ≤ ε := by
  have h : ∀ x : State (m + 1), ∃ k, rateStartDist a b (baseOrder m) (Equiv.refl _) x (2 * k) ≤ ε := fun x =>
    ((tendsto_startDist hm hκ x).eventually (ge_mem_nhds hε)).exists
  have h11 : ¬ (a = 1 ∧ b = 1) := by
    rintro ⟨rfl, rfl⟩
    norm_num at hκ
  choose k hk using h
  refine ⟨2 * ∑ x, k x, baseDist_le fun x => (startDist_antitone hm ha ha1 hb hb1 h11 x ?_).trans (hk x)⟩
  exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))

end CutoffRuleCellularAutomatonDriven
