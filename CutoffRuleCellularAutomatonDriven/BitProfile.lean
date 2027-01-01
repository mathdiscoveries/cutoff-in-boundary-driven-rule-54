/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Profile

/-!
# The profile for random bits

For the rates `a = b = p` with `0 < p < 1` and `p ≠ 1/2` the number `biasSum J` does not depend on the start, and it is
`m g(J / m)` with `g = profile q` and `q = |2 p - 1|`. In the base order the distance from the start
`x` is close to `normalDist (m g((t - c(x)) / (2 m) + 1 / 4))` for long rows, uniformly in `x` and `t`, and the largest
distance is close to `normalDist (m g(t / (2 m) - 1 / 4))`, uniformly in `t`.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

/-! ## The function `g` -/

section

variable {q : ℝ} (hq : 0 < q) (hq1 : q < 1)

include hq hq1

theorem one_sub_sq_pos : 0 < 1 - q ^ 2 := by nlinarith

theorem profile_floor_bounds (y : ℝ) : q ^ (2 * (⌊y⌋ + 1)) ≤ profile q y ∧ profile q y ≤ q ^ (2 * ⌊y⌋) := by
  have h1 := one_sub_sq_pos hq hq1
  have h2 := Int.fract_nonneg y
  have h3 := (Int.fract_lt_one y).le
  have h4 : 0 < q ^ (2 * ⌊y⌋) := zpow_pos hq _
  unfold profile
  constructor
  · rw [mul_add, zpow_add₀ hq.ne']
    refine mul_le_mul_of_nonneg_left ?_ h4.le
    rw [mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    nlinarith
  · exact mul_le_of_le_one_right h4.le (by nlinarith)

theorem profile_pos (y : ℝ) : 0 < profile q y :=
  (zpow_pos hq _).trans_le (profile_floor_bounds hq hq1 y).1

/-- The difference of two nearby values of `g`. -/
theorem profile_sub (y d : ℝ) (hd : 0 ≤ d) (hd1 : d < 1) :
    0 ≤ profile q y - profile q (y + d) ∧
      profile q y - profile q (y + d) ≤ (1 - q ^ 2) * q ^ (2 * ⌊y⌋) * d := by
  have h1 := one_sub_sq_pos hq hq1
  have h4 : 0 < q ^ (2 * ⌊y⌋) := zpow_pos hq _
  have f1 := Int.floor_le y
  have f2 := Int.lt_floor_add_one y
  have hfr : Int.fract y = y - ⌊y⌋ := rfl
  rcases lt_or_ge (y + d) (⌊y⌋ + 1) with h | h
  · have e1 : ⌊y + d⌋ = ⌊y⌋ := Int.floor_eq_iff.2 ⟨by linarith, h⟩
    have e2 : Int.fract (y + d) = y + d - ⌊y⌋ := by rw [← e1]; rfl
    unfold profile
    rw [e1, e2, hfr]
    have : 0 ≤ (1 - q ^ 2) * q ^ (2 * ⌊y⌋) * d := by positivity
    constructor
    · linarith
    · linarith
  · have e1 : ⌊y + d⌋ = ⌊y⌋ + 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have e2 : Int.fract (y + d) = y + d - (⌊y⌋ + 1) := by
      have : Int.fract (y + d) = y + d - ⌊y + d⌋ := rfl
      rw [this, e1]; push_cast; ring
    have e3 : q ^ (2 * (⌊y⌋ + 1)) = q ^ (2 * ⌊y⌋) * q ^ 2 := by
      rw [mul_add, zpow_add₀ hq.ne', mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    unfold profile
    rw [e1, e2, hfr, e3]
    set Q := q ^ (2 * ⌊y⌋)
    set r := y + d - (⌊y⌋ + 1) with hr
    have hr0 : 0 ≤ r := by linarith
    have e4 : y - (⌊y⌋ : ℝ) = 1 + r - d := by linarith
    have hdr : 0 ≤ d - r := by linarith
    rw [e4]
    have e5 : Q * (1 - (1 - q ^ 2) * (1 + r - d)) - Q * q ^ 2 * (1 - (1 - q ^ 2) * r) =
        (1 - q ^ 2) * Q * ((d - r) + q ^ 2 * r) := by ring
    rw [e5]
    have h5 : 0 ≤ (1 - q ^ 2) * Q := by positivity
    refine ⟨mul_nonneg h5 (by positivity), mul_le_mul_of_nonneg_left ?_ h5⟩
    nlinarith

theorem profile_antitone : Antitone (profile q) := by
  intro y y' h
  rcases lt_or_ge (y' - y) 1 with h1 | h1
  · have := (profile_sub hq hq1 y (y' - y) (by linarith) h1).1
    rw [add_sub_cancel] at this
    linarith
  · refine (profile_floor_bounds hq hq1 y').2.trans (le_trans ?_ (profile_floor_bounds hq hq1 y).1)
    refine zpow_le_zpow_right_of_le_one₀ hq hq1.le ?_
    have : ⌊y⌋ + 1 ≤ ⌊y'⌋ := by
      rw [← Int.floor_add_one]
      exact Int.floor_le_floor (by linarith)
    linarith

/-- This replaces the bound for `|log g(y) - log g(y')|` in the written proof. -/
theorem profile_ratio (y d : ℝ) (hd : 0 ≤ d) (hd1 : d < 1) :
    profile q y ≤ (1 + (1 - q ^ 2) / q ^ 4 * d) * profile q (y + d) := by
  have h1 := one_sub_sq_pos hq hq1
  have h2 := (profile_sub hq hq1 y d hd hd1).2
  have h3 : q ^ (2 * ⌊y⌋) * q ^ 4 ≤ profile q (y + d) := by
    refine le_trans ?_ (profile_floor_bounds hq hq1 (y + d)).1
    have e : q ^ (2 * ⌊y⌋) * q ^ 4 = q ^ (2 * (⌊y⌋ + 2)) := by
      rw [mul_add, zpow_add₀ hq.ne']
      congr 1
    rw [e]
    refine zpow_le_zpow_right_of_le_one₀ hq hq1.le ?_
    have : ⌊y + d⌋ ≤ ⌊y⌋ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_le_floor (by linarith)
    linarith
  have h4 : (1 - q ^ 2) * q ^ (2 * ⌊y⌋) * d ≤ (1 - q ^ 2) / q ^ 4 * d * profile q (y + d) := by
    calc _ = (1 - q ^ 2) / q ^ 4 * d * (q ^ (2 * ⌊y⌋) * q ^ 4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

theorem normalDist_profile_ratio (m : ℕ) (y d : ℝ) (hd : 0 ≤ d) (hd1 : d < 1) :
    normalDist (m * profile q (y + d)) ≤ normalDist (m * profile q y) ∧
      normalDist (m * profile q y) ≤ normalDist (m * profile q (y + d)) + (1 - q ^ 2) / q ^ 4 * d := by
  have h1 := one_sub_sq_pos hq hq1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨normalDist_mono (mul_le_mul_of_nonneg_left (profile_antitone hq hq1 (by linarith)) hm),
    normalDist_ratio (by positivity) ?_⟩
  calc _ ≤ (m : ℝ) * ((1 + (1 - q ^ 2) / q ^ 4 * d) * profile q (y + d)) :=
        mul_le_mul_of_nonneg_left (profile_ratio hq hq1 y d hd hd1) hm
    _ = _ := by ring

end

/-! ## Random bits -/

section

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2)

theorem sum_two_values (k r : ℕ) (c : ℝ) :
    ∑ i ∈ Finset.range (k + r), (if i < k then (1 : ℝ) else c) = k + r * c := by
  rw [Finset.sum_range_add, Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi),
    Finset.sum_congr rfl fun i _ => ite_eq_right (not_lt.2 (Nat.le_add_right k i))]
  simp

include hp1 in
theorem letterLaw_half (w : Bool) : letterLaw p p w = 1 / 2 := by
  have h1 : 1 - (p + p - 1) ≠ 0 := fun hc => hp1.ne (by linarith)
  have h2 : (1 - p) / (1 - (p + p - 1)) = 1 / 2 := by rw [div_eq_div_iff h1 two_ne_zero]; ring
  cases w <;> simp only [letterLaw, ite_true, Bool.false_eq_true, ite_false, h2]

include hp1 in
theorem letterSign_half (w : Bool) : letterSign p p w ^ 2 = 1 := by
  cases w <;> simp [letterSign, letterLaw_half hp1]

include hp0 hp1 hp in
theorem q_bounds : 0 < |2 * p - 1| ∧ |2 * p - 1| < 1 :=
  ⟨abs_pos.2 fun h => hp (by linarith), abs_lt.2 ⟨by linarith, by linarith⟩⟩

include hp0 hp1 hp in
/-- The formula `S_x(J) = m g(J / m)`. -/
theorem biasSum_half {m : ℕ} (hm : 1 ≤ m) (J : ℕ) (u : Fin m → Bool) :
    biasSum p p J u = m * profile |2 * p - 1| ((J : ℝ) / m) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨hq, hq1⟩ := q_bounds hp0 hp1 hp
  set q := |2 * p - 1| with hqdef
  have hsq : (p + p - 1) ^ 2 = q ^ 2 := by rw [hqdef, sq_abs]; ring
  have hfloor : ⌊(J : ℝ) / m⌋ = ((J / m : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h4 := Nat.lt_div_mul_add (a := J) hm
    rw [Int.cast_natCast]
    constructor
    · exact Nat.cast_div_le
    · rw [div_lt_iff₀ hm0]
      have : (J : ℝ) < ((J / m * m + m : ℕ) : ℝ) := Nat.cast_lt.2 h4
      rw [Nat.cast_add, Nat.cast_mul] at this
      linarith
  have hmod : (J : ℝ) = m * (J / m : ℕ) + (J % m : ℕ) := by exact_mod_cast (Nat.div_add_mod J m).symm
  have hfract : Int.fract ((J : ℝ) / m) = (J % m : ℕ) / m := by
    have : Int.fract ((J : ℝ) / m) = (J : ℝ) / m - ⌊(J : ℝ) / m⌋ := rfl
    rw [this, hfloor, Int.cast_natCast, eq_div_iff hm0.ne', sub_mul, div_mul_cancel₀ _ hm0.ne']
    linarith
  have hr : J % m < m := Nat.mod_lt _ hm
  have hterm : ∀ i : Fin m, wordBias p p J u i ^ 2 =
      (q ^ 2) ^ (J / m) * (if i.val < m - J % m then 1 else q ^ 2) := by
    intro i
    unfold wordBias
    rw [mul_pow, letterSign_half hp1, mul_one, pow_sq_comm, hsq]
    have h1 := Nat.div_add_mod J m
    have hi := i.isLt
    split_ifs with h
    · have : (J + i.val) / m = J / m := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · rw [mul_comm]; omega
        · rw [Nat.succ_mul, mul_comm]; omega
      rw [this, mul_one]
    · have : (J + i.val) / m = J / m + 1 := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · rw [Nat.succ_mul, mul_comm]; omega
        · rw [Nat.succ_mul, Nat.succ_mul, mul_comm]; omega
      rw [this, pow_succ]
  have hcount : ∑ i : Fin m, (if i.val < m - J % m then (1 : ℝ) else q ^ 2) =
      (m - J % m : ℕ) + (J % m : ℕ) * q ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < m - J % m then (1 : ℝ) else q ^ 2) m]
    have e : m = (m - J % m) + J % m := by omega
    rw [show Finset.range m = Finset.range ((m - J % m) + J % m) by rw [← e]]
    generalize m - J % m = k
    generalize J % m = r
    exact sum_two_values k r _
  unfold biasSum
  simp only [hterm]
  rw [← Finset.mul_sum, hcount]
  unfold profile
  rw [hfloor, hfract, Nat.cast_sub hr.le]
  have e : q ^ (2 * ((J / m : ℕ) : ℤ)) = (q ^ 2) ^ (J / m) := by
    rw [zpow_mul, zpow_natCast]
    rfl
  rw [e]
  field_simp
  ring

include hp0 hp1 hp in
/-- The distance from every start in the base order, uniformly in the start and the time. -/
theorem startDist_bit_profile {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 1 ≤ m → ∀ (x : State (m + 1)) (t : ℕ),
    |rateStartDist p p (baseOrder m) (Equiv.refl _) x t -
      normalDist (m * profile |2 * p - 1| (((t : ℝ) - clock x) / (2 * m) + 1 / 4))| ≤ δ := by
  obtain ⟨hq, hq1⟩ := q_bounds hp0 hp1 hp
  have hκ : p + p - 1 ≠ 0 := fun h => hp (by linarith)
  have hκ1 : |p + p - 1| < 1 := by rwa [show p + p - 1 = 2 * p - 1 by ring]
  obtain ⟨N₁, hN₁⟩ := startDist_profile hp0.le hp1 hp0.le hp1 hκ hκ1 (ε := δ / 2) (by positivity)
  set q := |2 * p - 1| with hqdef
  have hK : 0 < (1 - q ^ 2) / q ^ 4 := div_pos (one_sub_sq_pos hq hq1) (by positivity)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (tendsto_normalDist.eventually_const_lt (show 1 - δ / 2 < 1 by linarith))
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (max s₀ (max 2 ((1 - q ^ 2) / q ^ 4 / (δ / 2))))
  refine ⟨max N₁ N₂, fun m hmN hm x t => ?_⟩
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hbig := hN₂.trans (Nat.cast_le.2 ((le_max_right _ _).trans hmN) : ((N₂ : ℕ) : ℝ) ≤ m)
  have b1 : s₀ ≤ m := (le_max_left _ _).trans hbig
  have b2 : (2 : ℝ) ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
  have b3 : (1 - q ^ 2) / q ^ 4 * (1 / m) ≤ δ / 2 := by
    have : (1 - q ^ 2) / q ^ 4 / (δ / 2) ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hbig
    rw [div_le_iff₀ (by positivity)] at this
    rw [mul_one_div, div_le_iff₀ hm0]
    linarith
  set y := ((t : ℝ) - clock x) / (2 * m) + 1 / 4 with hy
  set c := (m : ℝ) * y with hc
  have hcentre : centre p p x t = c := by
    unfold centre
    rw [letterLaw_half hp1, hc, hy]
    field_simp
    ring
  -- the value at the integer part and the value at the real number
  have hround : |normalDist (m * profile q ((⌊c⌋₊ : ℕ) / m)) - normalDist (m * profile q y)| ≤ δ / 2 := by
    rcases le_total 0 c with h | h
    · have f1 := Nat.floor_le h
      have f2 := Nat.lt_floor_add_one c
      have e1 : y = (⌊c⌋₊ : ℕ) / m + (c - ⌊c⌋₊) / m := by rw [hc]; field_simp; ring
      have d0 : 0 ≤ (c - ⌊c⌋₊) / m := div_nonneg (by linarith) hm0.le
      have d1 : (c - ⌊c⌋₊) / m ≤ 1 / m := div_le_div_of_nonneg_right (by linarith) hm0.le
      have d2 : (1 : ℝ) / m < 1 := by rw [div_lt_one hm0]; linarith
      obtain ⟨g1, g2⟩ := normalDist_profile_ratio hq hq1 m ((⌊c⌋₊ : ℕ) / m) _ d0 (d1.trans_lt d2)
      rw [← e1] at g1 g2
      have g3 := (mul_le_mul_of_nonneg_left d1 hK.le).trans b3
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hy0 : y ≤ 0 := by
        by_contra hcon
        exact absurd (mul_pos hm0 (not_le.1 hcon)) (not_lt.2 h)
      rw [Nat.floor_of_nonpos h]
      have p0 : profile q 0 = 1 := by simp [profile]
      have h1 : 1 ≤ profile q y := p0 ▸ profile_antitone hq hq1 hy0
      have h2 := hs₀ _ (b1.trans (le_mul_of_one_le_right hm0.le h1))
      have h3 := hs₀ _ b1
      have h4 := normalDist_le_one (m * profile q y)
      have h5 := normalDist_le_one m
      rw [Nat.cast_zero, zero_div, p0, mul_one, abs_le]
      constructor <;> linarith
  have h1 := hN₁ m ((le_max_left _ _).trans hmN) hm x t
  rw [hcentre, biasSum_half hp0 hp1 hp hm] at h1
  rw [abs_le] at h1 hround ⊢
  constructor <;> linarith [h1.1, h1.2, hround.1, hround.2]

include hp0 hp1 hp in
/-- Theorem 2(ii) for the base order. The largest distance is the one for the largest clock, up to the error. -/
theorem baseDist_profile {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 1 ≤ m → ∀ t : ℕ,
    |baseDist m p p t - normalDist (m * profile |2 * p - 1| ((t : ℝ) / (2 * m) - 1 / 4))| ≤ δ := by
  obtain ⟨hq, hq1⟩ := q_bounds hp0 hp1 hp
  obtain ⟨N, hN⟩ := startDist_bit_profile hp0 hp1 hp hδ
  refine ⟨N, fun m hmN hm t => ?_⟩
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hshift : ((t : ℝ) - m) / (2 * m) + 1 / 4 = (t : ℝ) / (2 * m) - 1 / 4 := by field_simp; ring
  rw [abs_le]
  constructor
  · obtain ⟨x, -, hx⟩ := exists_clock_max hm
    have h1 := (abs_le.1 (hN m hmN hm x t)).1
    rw [hx, hshift] at h1
    linarith [startDist_le_baseDist p p x t]
  · rw [sub_le_iff_le_add]
    refine baseDist_le fun x => ?_
    have h1 := (abs_le.1 (hN m hmN hm x t)).2
    have h2 : (clock x : ℝ) ≤ m := by exact_mod_cast clock_le hm x
    have h3 : (t : ℝ) / (2 * m) - 1 / 4 ≤ ((t : ℝ) - clock x) / (2 * m) + 1 / 4 := by
      rw [← hshift]
      gcongr
    have h4 := normalDist_mono (mul_le_mul_of_nonneg_left (profile_antitone hq hq1 h3) hm0.le)
    linarith

end

end CutoffRuleCellularAutomatonDriven
