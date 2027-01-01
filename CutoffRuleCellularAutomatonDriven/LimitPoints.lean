/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.BitProfile
public import CutoffRuleCellularAutomatonDriven.Cutoff
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The limit points inside the cutoff window

For random bits, `0 < p < 1`, `p ≠ 1/2` and `q = |2 p - 1|`, the distance in the base order at the time
`⌊m log m / log (1 / q) + θ m⌋` is close to `normalDist (q ^ (θ - 1/2) η({z_m}))`, where
`z_m = log m / (2 log (1 / q)) + θ / 2 - 1/4` and `η(f) = q ^ (-2 f) (1 - (1 - q ^ 2) f)`. The numbers `z_m` tend to
infinity with steps that tend to `0`, so their fractional parts come close to every number in `[0, 1)`, and the limit
points are the values of a continuous function on an interval.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

/-- The function `η(f) = q ^ (-2 f) (1 - (1 - q ^ 2) f)`. -/
noncomputable def ripple (q f : ℝ) : ℝ := q ^ (-(2 * f)) * (1 - (1 - q ^ 2) * f)

section

variable {q : ℝ} (hq : 0 < q) (hq1 : q < 1)

include hq hq1

omit hq1 in
theorem profile_eq_ripple (y : ℝ) : profile q y = q ^ (2 * y) * ripple q (Int.fract y) := by
  unfold profile ripple
  rw [← mul_assoc, ← Real.rpow_add hq]
  congr 1
  rw [← Real.rpow_intCast]
  congr 1
  have : Int.fract y = y - ⌊y⌋ := rfl
  rw [this]
  push_cast
  ring

theorem log_inv_pos' : 0 < Real.log (1 / q) := Real.log_pos ((one_lt_div hq).2 hq1)

/-- The number `(1 - q ^ 2) / (2 ℓ)` lies strictly between `q ^ 2` and `1`. -/
theorem slope_bounds : q ^ 2 < (1 - q ^ 2) / (2 * Real.log (1 / q)) ∧ (1 - q ^ 2) / (2 * Real.log (1 / q)) < 1 := by
  have hl := log_inv_pos' hq hq1
  have h2 : 2 * Real.log (1 / q) = -Real.log (q ^ 2) := by
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  have hq2 : 0 < q ^ 2 := by positivity
  have hq3 : q ^ 2 ≠ 1 := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by positivity), h2]
    have h3 := Real.log_lt_sub_one_of_pos (inv_pos.2 hq2) (by rwa [ne_eq, inv_eq_one])
    rw [Real.log_inv] at h3
    calc q ^ 2 * -Real.log (q ^ 2) < q ^ 2 * ((q ^ 2)⁻¹ - 1) := mul_lt_mul_of_pos_left h3 hq2
      _ = 1 - q ^ 2 := by field_simp
  · rw [div_lt_one (by positivity), h2]
    linarith [Real.log_lt_sub_one_of_pos hq2 hq3]

theorem one_lt_oscillation : 1 < oscillation q := by
  obtain ⟨h1, h2⟩ := slope_bounds hq hq1
  have h0 : 0 < (1 - q ^ 2) / (2 * Real.log (1 / q)) := (by positivity : (0 : ℝ) < q ^ 2).trans h1
  unfold oscillation
  rw [← inv_div (1 - q ^ 2)]
  set x := (1 - q ^ 2) / (2 * Real.log (1 / q))
  have h3 : x⁻¹ - 1 ≠ 0 := by
    have := (one_lt_inv₀ h0).2 h2
    linarith
  have h4 := Real.add_one_lt_exp h3
  calc (1 : ℝ) = x * (x⁻¹ - 1 + 1) := by rw [sub_add_cancel, mul_inv_cancel₀ h0.ne']
    _ < _ := mul_lt_mul_of_pos_left h4 h0

omit hq1 in
theorem rpow_eq_exp (f : ℝ) : q ^ (-(2 * f)) = Real.exp (2 * Real.log (1 / q) * f) := by
  rw [Real.rpow_def_of_pos hq, one_div, Real.log_inv]
  congr 1
  ring

theorem ripple_le (f : ℝ) : ripple q f ≤ oscillation q := by
  obtain ⟨h1, h2⟩ := slope_bounds hq hq1
  have hl := log_inv_pos' hq hq1
  have hc := one_sub_sq_pos hq hq1
  have h0 : 0 < (1 - q ^ 2) / (2 * Real.log (1 / q)) := (by positivity : (0 : ℝ) < q ^ 2).trans h1
  unfold ripple oscillation
  rw [rpow_eq_exp hq]
  set x := (1 - q ^ 2) / (2 * Real.log (1 / q)) with hx
  have e1 : 1 - (1 - q ^ 2) * f = x * ((1 - (1 - q ^ 2) * f) / x) := by field_simp
  have e2 : (1 - (1 - q ^ 2) * f) / x ≤ Real.exp ((1 - (1 - q ^ 2) * f) / x - 1) := by
    linarith [Real.add_one_le_exp ((1 - (1 - q ^ 2) * f) / x - 1)]
  have e3 : Real.exp (2 * Real.log (1 / q) * f) * Real.exp ((1 - (1 - q ^ 2) * f) / x - 1) =
      Real.exp (2 * Real.log (1 / q) / (1 - q ^ 2) - 1) := by
    rw [← Real.exp_add]
    congr 1
    rw [hx]
    field_simp
    ring
  calc _ = x * (Real.exp (2 * Real.log (1 / q) * f) * ((1 - (1 - q ^ 2) * f) / x)) := by
        rw [e1]; field_simp
    _ ≤ x * (Real.exp (2 * Real.log (1 / q) * f) * Real.exp ((1 - (1 - q ^ 2) * f) / x - 1)) := by gcongr
    _ = _ := by rw [e3]

/-- The point `f* = 1 / (1 - q ^ 2) - 1 / (2 ℓ)`, where `η` takes its largest value. -/
theorem ripple_top : ∃ f : ℝ, 0 ≤ f ∧ f < 1 ∧ ripple q f = oscillation q ∧
    f = 1 / (1 - q ^ 2) - 1 / (2 * Real.log (1 / q)) := by
  obtain ⟨h1, h2⟩ := slope_bounds hq hq1
  have hl := log_inv_pos' hq hq1
  have hc := one_sub_sq_pos hq hq1
  set x := (1 - q ^ 2) / (2 * Real.log (1 / q)) with hx
  refine ⟨(1 - x) / (1 - q ^ 2), div_nonneg (by linarith) hc.le, (div_lt_one hc).2 (by linarith), ?_, by
    rw [hx]; field_simp⟩
  unfold ripple oscillation
  rw [rpow_eq_exp hq, ← hx, mul_comm]
  have e1 : 1 - (1 - q ^ 2) * ((1 - x) / (1 - q ^ 2)) = x := by field_simp; ring
  rw [e1]
  congr 2
  rw [hx]
  field_simp

omit hq1 in
theorem one_le_ripple {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) : 1 ≤ ripple q f := by
  have h := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - f by linarith) h0 zero_le_one
    (show (0 : ℝ) ≤ q ^ 2 by positivity) (by ring)
  rw [Real.one_rpow, one_mul, ← Real.rpow_natCast q 2, ← Real.rpow_mul hq.le, Real.rpow_natCast] at h
  unfold ripple
  rw [Real.rpow_neg hq.le, ← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos hq _)]
  calc q ^ (2 * f) = q ^ (((2 : ℕ) : ℝ) * f) := by norm_num
    _ ≤ _ := h
    _ = _ := by ring

omit hq hq1 in
theorem ripple_zero : ripple q 0 = 1 := by simp [ripple]

omit hq1 in
/-- With `ripple_zero` and `ripple_continuous`: `η` is continuous on the circle `ℝ/ℤ`. -/
theorem ripple_one : ripple q 1 = 1 := by
  unfold ripple
  rw [mul_one, mul_one, sub_sub_cancel, Real.rpow_neg hq.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  exact inv_mul_cancel₀ (by positivity)

omit hq1 in
theorem ripple_continuous : Continuous (ripple q) := by
  unfold ripple
  exact ((Real.continuous_const_rpow hq.ne').comp (by fun_prop)).mul (by fun_prop)

end

/-- The density step in the proof of Theorem 2(iii): the fractional parts of a sequence that tends to infinity with steps
that tend to `0` lie in the interval `[f, f + e)`, with `0 ≤ f < f + e ≤ 1`, infinitely often. -/
theorem frequently_fract {z : ℕ → ℝ} (hz : Tendsto z atTop atTop)
    (hstep : Tendsto (fun m => z (m + 1) - z m) atTop (𝓝 0)) {f : ℝ} (h0 : 0 ≤ f) {e : ℝ} (he : 0 < e)
    (hfe : f + e ≤ 1) : ∃ᶠ m in atTop, f ≤ Int.fract (z m) ∧ Int.fract (z m) < f + e := by
  classical
  rw [frequently_atTop]
  intro N
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hstep.eventually_lt_const he)
  set N₂ := max N N₁
  obtain ⟨K, hK⟩ := exists_int_gt (z N₂)
  have hex : ∃ m, N₂ ≤ m ∧ K + f ≤ z m := ((eventually_ge_atTop N₂).and (hz.eventually_ge_atTop (K + f))).exists
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  set m := Nat.find hex with hm
  have h3 : N₂ < m := by
    refine lt_of_le_of_ne h1 fun hc => ?_
    rw [← hc] at h2
    linarith
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h4 : z k < K + f := by
    have := Nat.find_min hex (m := k) (by omega)
    by_contra hc
    exact this ⟨by omega, not_lt.1 hc⟩
  have h5 := hN₁ k ((show N₁ ≤ N₂ from le_max_right _ _).trans (show N₂ ≤ k by omega))
  rw [← hk] at h5
  have h6 : ⌊z m⌋ = K := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  have h7 : Int.fract (z m) = z m - K := by rw [← h6]; rfl
  exact ⟨m, (le_max_left _ _).trans h1, by rw [h7]; linarith, by rw [h7]; linarith⟩

/-- The number `z_m = log m / (2 ℓ) + θ / 2 - 1/4`. -/
noncomputable def windowPhase (q θ : ℝ) (m : ℕ) : ℝ := Real.log m / (2 * Real.log (1 / q)) + θ / 2 - 1 / 4

theorem tendsto_windowPhase {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (θ : ℝ) :
    Tendsto (windowPhase q θ) atTop atTop ∧
      Tendsto (fun m => windowPhase q θ (m + 1) - windowPhase q θ m) atTop (𝓝 0) := by
  have hl := log_inv_pos' hq hq1
  constructor
  · unfold windowPhase
    refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ ?_)
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)
  · have h1 : Tendsto (fun m : ℕ => 1 / (m : ℝ) * (1 / (2 * Real.log (1 / q)))) atTop (𝓝 0) := by
      have := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ) |>.mul_const (1 / (2 * Real.log (1 / q)))
      rwa [zero_mul] at this
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
      have : Real.log m ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_le_log hm0 (by push_cast; linarith)
      have := div_le_div_of_nonneg_right this (show 0 ≤ 2 * Real.log (1 / q) by positivity)
      unfold windowPhase
      linarith
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
      have h2 : Real.log ((m + 1 : ℕ) : ℝ) - Real.log m ≤ 1 / m := by
        rw [← Real.log_div (by positivity) hm0.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        push_cast
        field_simp
        ring
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 / (2 * Real.log (1 / q)) by positivity)
      unfold windowPhase
      refine le_trans (le_of_eq ?_) h3
      ring

/-- The exact value `m g(z_m) = q ^ (θ - 1/2) η({z_m})`. -/
theorem mul_profile_phase {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (θ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    m * profile q (windowPhase q θ m) = q ^ (θ - 1 / 2) * ripple q (Int.fract (windowPhase q θ m)) := by
  have h := rpow_time hq.ne' (by rwa [abs_of_pos hq]) hm (θ - 1 / 2)
  rw [abs_of_pos hq] at h
  rw [profile_eq_ripple hq, ← mul_assoc]
  congr 1
  rw [← h]
  congr 2
  unfold windowPhase
  have hl := log_inv_pos' hq hq1
  field_simp
  ring

section

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2)

include hp0 hp1 hp

theorem tendsto_window_sub (θ : ℝ) : Tendsto (fun m : ℕ => baseDist m p p (windowTime |2 * p - 1| θ m) -
    normalDist (|2 * p - 1| ^ (θ - 1 / 2) * ripple |2 * p - 1| (Int.fract (windowPhase |2 * p - 1| θ m)))) atTop
      (𝓝 0) := by
  obtain ⟨hq, hq1⟩ := q_bounds hp0 hp1 hp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := baseDist_profile hp0 hp1 hp (δ := ε / 3) (by positivity)
  set q := |2 * p - 1| with hqdef
  have hl := log_inv_pos' hq hq1
  have hK : 0 < (1 - q ^ 2) / q ^ 4 := div_pos (one_sub_sq_pos hq hq1) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((1 - q ^ 2) / q ^ 4 / (ε / 3))
  have hpos : ∀ᶠ m : ℕ in atTop, 0 ≤ Real.log m / Real.log (1 / q) + θ := by
    have : Tendsto (fun m : ℕ => Real.log m / Real.log (1 / q) + θ) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hl)
    exact this.eventually_ge_atTop 0
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hpos
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun m hm => ?_⟩
  have hm2 : 2 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm1
  have h1 := hN₁ m (((le_max_left _ _).trans (le_max_left _ _)).trans hm) hm1 (windowTime q θ m)
  rw [← mul_profile_phase hq hq1 θ hm1]
  set z := windowPhase q θ m with hz
  set y := (windowTime q θ m : ℝ) / (2 * m) - 1 / 4 with hy
  have hval : 0 ≤ (m : ℝ) * Real.log m / Real.log (1 / q) + θ * m := by
    have := mul_nonneg hm0.le (hN₃ m (((le_max_left _ _).trans (le_max_right _ _)).trans hm))
    calc _ ≤ _ := this
      _ = _ := by ring
  have f1 : (windowTime q θ m : ℝ) ≤ (m : ℝ) * Real.log m / Real.log (1 / q) + θ * m := Nat.floor_le hval
  have f2 : (m : ℝ) * Real.log m / Real.log (1 / q) + θ * m < windowTime q θ m + 1 := Nat.lt_floor_add_one _
  have e1 : z - y = ((m : ℝ) * Real.log m / Real.log (1 / q) + θ * m - windowTime q θ m) / (2 * m) := by
    rw [hz, hy]
    unfold windowPhase
    field_simp
    ring
  have d0 : 0 ≤ z - y := by rw [e1]; exact div_nonneg (by linarith) (by positivity)
  have d1 : z - y ≤ 1 / m := by
    rw [e1, div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  have d2 : (1 : ℝ) / m < 1 := by
    rw [div_lt_one hm0]
    exact_mod_cast hm2
  obtain ⟨g1, g2⟩ := normalDist_profile_ratio hq hq1 m y (z - y) d0 (d1.trans_lt d2)
  rw [add_sub_cancel] at g1 g2
  have g3 : (1 - q ^ 2) / q ^ 4 * (z - y) ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_left d1 hK.le).trans ?_
    have : (1 - q ^ 2) / q ^ 4 / (ε / 3) ≤ m :=
      hN₂.trans (Nat.cast_le.2 (((le_max_right _ _).trans (le_max_left _ _)).trans hm))
    rw [div_le_iff₀ (by positivity)] at this
    rw [mul_one_div, div_le_iff₀ hm0]
    linarith
  rw [Real.dist_eq, sub_zero, abs_lt]
  rw [abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

omit hp0 hp1 hp in
/-- The interval of limit points in Theorem 2(iii) has positive length, so there is no limiting profile. -/
theorem limit_interval_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (θ : ℝ) :
    normalDist (q ^ (θ - 1 / 2)) < normalDist (oscillation q * q ^ (θ - 1 / 2)) := by
  have h := Real.rpow_pos_of_pos hq (θ - 1 / 2)
  exact normalDist_lt h.le (lt_mul_of_one_lt_left h (one_lt_oscillation hq hq1))

/-- Theorem 2(iii) for the base order. -/
theorem baseDist_limit_points (θ : ℝ) :
    {L : ℝ | MapClusterPt L atTop fun m : ℕ => baseDist m p p (windowTime |2 * p - 1| θ m)} =
      Set.Icc (normalDist (|2 * p - 1| ^ (θ - 1 / 2)))
        (normalDist (oscillation |2 * p - 1| * |2 * p - 1| ^ (θ - 1 / 2))) := by
  obtain ⟨hq, hq1⟩ := q_bounds hp0 hp1 hp
  have hlim := tendsto_window_sub hp0 hp1 hp θ
  set q := |2 * p - 1| with hqdef
  set A := q ^ (θ - 1 / 2) with hA
  have hA0 : 0 < A := Real.rpow_pos_of_pos hq _
  let G : ℝ → ℝ := fun f => normalDist (A * ripple q f)
  have hG : Continuous G := normalDist_continuous.comp (continuous_const.mul (ripple_continuous hq))
  have hbounds : ∀ m, normalDist A ≤ G (Int.fract (windowPhase q θ m)) ∧
      G (Int.fract (windowPhase q θ m)) ≤ normalDist (oscillation q * A) := by
    intro m
    constructor
    · exact normalDist_mono (le_mul_of_one_le_right hA0.le
        (one_le_ripple hq (Int.fract_nonneg _) (Int.fract_lt_one _).le))
    · refine normalDist_mono ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (ripple_le hq hq1 _) hA0.le
  ext L
  rw [Set.mem_ofPred_eq, mapClusterPt_iff_frequently]
  constructor
  · intro h
    constructor
    · by_contra hc
      push Not at hc
      set e := (normalDist A - L) / 2 with he
      have h1 := h (Metric.ball L e) (Metric.ball_mem_nhds L (by linarith))
      obtain ⟨m, h2, h3⟩ := (h1.and_eventually (Metric.tendsto_nhds.1 hlim e (by linarith))).exists
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h2
      rw [Real.dist_eq, sub_zero, abs_lt] at h3
      have h4 := (hbounds m).1
      change _ < _ - G _ ∧ _ - G _ < _ at h3
      linarith [h2.2, h3.1]
    · by_contra hc
      push Not at hc
      set e := (L - normalDist (oscillation q * A)) / 2 with he
      have h1 := h (Metric.ball L e) (Metric.ball_mem_nhds L (by linarith))
      obtain ⟨m, h2, h3⟩ := (h1.and_eventually (Metric.tendsto_nhds.1 hlim e (by linarith))).exists
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h2
      rw [Real.dist_eq, sub_zero, abs_lt] at h3
      have h4 := (hbounds m).2
      change _ < _ - G _ ∧ _ - G _ < _ at h3
      linarith [h2.1, h3.2]
  · intro hL s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
    obtain ⟨fs, g0, g1, g2, -⟩ := ripple_top hq hq1
    have hG0 : G 0 = normalDist A := by simp only [G, ripple_zero, mul_one]
    have hGs : G fs = normalDist (oscillation q * A) := by simp only [G, g2]; rw [mul_comm]
    obtain ⟨f, ⟨hf0, hf1⟩, hfL⟩ := intermediate_value_Icc g0 hG.continuousOn
      (show L ∈ Set.Icc (G 0) (G fs) by rwa [hG0, hGs])
    obtain ⟨δ, hδ, hδG⟩ := Metric.continuous_iff.1 hG f (ε / 2) (by positivity)
    have hf2 : f < 1 := hf1.trans_lt g1
    obtain ⟨t1, t2⟩ := tendsto_windowPhase hq hq1 θ
    have he : 0 < min δ (1 - f) := lt_min hδ (by linarith)
    have hfreq := frequently_fract t1 t2 hf0 he (by linarith [min_le_right δ (1 - f)])
    refine (hfreq.and_eventually (Metric.tendsto_nhds.1 hlim (ε / 2) (by positivity))).mono fun m ⟨⟨h1, h2⟩, h3⟩ => ?_
    refine hball ?_
    have h4 := hδG (Int.fract (windowPhase q θ m)) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (1 - f)])
    rw [hfL, Real.dist_eq, abs_lt] at h4
    rw [Real.dist_eq, sub_zero, abs_lt] at h3
    change _ < _ - G _ ∧ _ - G _ < _ at h3
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

end

end CutoffRuleCellularAutomatonDriven
