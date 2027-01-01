/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Profile

/-!
# The cutoff window

First, let `L > 0` and `θ ≥ 0` be real numbers. Let a distance be at most `ε` from the time `m log m / L + θ m` on and
larger than `ε` up to the time `m log m / L - θ m`, for all large `m`, and let it be at most `ε` at some time for every
`m ≥ 1`. Then the first time at which it
is at most `ε` differs from `n log n / L`, with `n = m + 1`, by at most a constant times `n`. Secondly, this is applied to
the row of `n` cells in the base order with rates `a, b ∈ [0, 1)` and `a + b - 1 ≠ 0`, `|a + b - 1| < 1`.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

/-! ## From bounds to a window -/

theorem mul_log_succ (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - m * Real.log m ∧
      ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - m * Real.log m ≤ ((m + 1 : ℕ) : ℝ) := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  have h1 : Real.log ((m : ℝ) + 1) ≤ m := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < m + 1 by linarith)]
  have h2 : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h3 : Real.log m ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have h4 : m * (Real.log ((m : ℝ) + 1) - Real.log m) ≤ 1 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / m by positivity)
    have h5 : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
    rw [h5] at this
    calc _ ≤ (m : ℝ) * (1 / m) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 := by field_simp
  constructor <;> nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by linarith) (sub_nonneg.2 h3)]

/-- The last step in the proofs of Theorem 2(i) and Theorem 4. -/
theorem window_of_bounds {L ε θ : ℝ} (hL : 0 < L) (hθ : 0 ≤ θ) (D : ℕ → ℕ → ℝ) (hex : ∀ m, 1 ≤ m → ∃ t, D m t ≤ ε)
    (N : ℕ) (hup : ∀ m, N ≤ m → 1 ≤ m → ∀ t : ℕ, m * Real.log m / L + θ * m ≤ t → D m t ≤ ε)
    (hlow : ∀ m, N ≤ m → 1 ≤ m → ∀ t : ℕ, (t : ℝ) ≤ m * Real.log m / L - θ * m → ε < D m t) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ, IsLeast {t : ℕ | D m t ≤ ε} T ∧
      |(T : ℝ) - ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) / L| ≤ C * ((m + 1 : ℕ) : ℝ) := by
  classical
  let T : ℕ → ℕ := fun m => if h : ∃ t, D m t ≤ ε then Nat.find h else 0
  have hT : ∀ m, 1 ≤ m → IsLeast {t : ℕ | D m t ≤ ε} (T m) := by
    intro m hm
    have h := hex m hm
    have e : T m = Nat.find h := dite_eq_left h
    rw [e]
    exact ⟨Nat.find_spec h, fun t ht => Nat.find_min' h ht⟩
  let R : ℕ → ℝ := fun m => |(T m : ℝ) - ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) / L|
  have hR0 : ∀ m, 0 ≤ R m := fun m => abs_nonneg _
  have hsum0 : 0 ≤ ∑ m ∈ Finset.range N, R m := Finset.sum_nonneg fun m _ => hR0 m
  refine ⟨θ + 1 + 1 / L + ∑ m ∈ Finset.range N, R m, fun m hm => ⟨T m, hT m hm, ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
  have hL' : 0 < 1 / L := by positivity
  rcases lt_or_ge m N with h | h
  · have h1 : R m ≤ ∑ m ∈ Finset.range N, R m :=
      Finset.single_le_sum (fun i _ => hR0 i) (Finset.mem_range.2 h)
    calc R m ≤ (θ + 1 + 1 / L + ∑ m ∈ Finset.range N, R m) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hn1 (by linarith)
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h0 : 0 ≤ m * Real.log m / L := div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hm1)) hL.le
    have hθm : 0 ≤ θ * m := mul_nonneg hθ (by linarith)
    have h1 : (T m : ℝ) ≤ m * Real.log m / L + θ * m + 1 := by
      have a1 := (hT m hm).2 (hup m h hm ⌈m * Real.log m / L + θ * m⌉₊ (Nat.le_ceil _))
      have a2 := Nat.ceil_lt_add_one (add_nonneg h0 hθm)
      have a3 : (T m : ℝ) ≤ ⌈m * Real.log m / L + θ * m⌉₊ := by exact_mod_cast a1
      linarith
    have h2 : m * Real.log m / L - θ * m < T m := by
      by_contra hc
      exact absurd (hT m hm).1 (not_le.2 (hlow m h hm _ (not_lt.1 hc)))
    obtain ⟨h3, h4⟩ := mul_log_succ m hm
    have h5 : ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) / L - m * Real.log m / L =
        1 / L * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - m * Real.log m) := by ring
    have h6 := mul_le_mul_of_nonneg_left h4 hL'.le
    have h7 := mul_nonneg hL'.le h3
    have h8 : θ * m ≤ θ * ((m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by push_cast; linarith) hθ
    have h9 : 0 ≤ (∑ m ∈ Finset.range N, R m) * ((m + 1 : ℕ) : ℝ) := mul_nonneg hsum0 (by linarith)
    rw [abs_le]
    constructor
    · linarith
    · linarith

/-! ## Powers at the cutoff time -/

section

variable {κ : ℝ} (hκ : κ ≠ 0) (hκ1 : |κ| < 1)

include hκ hκ1

theorem log_inv_pos : 0 < Real.log (1 / |κ|) :=
  Real.log_pos ((one_lt_div (abs_pos.2 hκ)).2 hκ1)

/-- The powers `|κ| ^ (t / m)` at the time `t = m log m / L + θ m`. -/
theorem rpow_time {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    (m : ℝ) * |κ| ^ (Real.log m / Real.log (1 / |κ|) + θ) = |κ| ^ θ := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h0 : 0 < |κ| := abs_pos.2 hκ
  have hL := log_inv_pos hκ hκ1
  have h1 : |κ| ^ (Real.log m / Real.log (1 / |κ|)) = (m : ℝ)⁻¹ := by
    rw [one_div, Real.log_inv] at hL ⊢
    have h2 : Real.log |κ| ≠ 0 := by linarith
    have h3 : Real.log |κ| * (Real.log m / -Real.log |κ|) = -Real.log m := by field_simp
    rw [Real.rpow_def_of_pos h0, h3, Real.exp_neg, Real.exp_log hm0]
  rw [Real.rpow_add h0, h1, ← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul]

theorem tendsto_rpow_neg : Tendsto (fun θ : ℝ => |κ| ^ (-θ)) atTop atTop := by
  have h0 : 0 < |κ| := abs_pos.2 hκ
  simp only [Real.rpow_neg h0.le, ← Real.inv_rpow h0.le]
  exact tendsto_rpow_atTop_of_base_gt_one _ ((one_lt_inv₀ h0).2 hκ1)

end

/-! ## Two rates below 1 -/

section

variable {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (hκ : a + b - 1 ≠ 0) (hκ1 : |a + b - 1| < 1)

include ha ha1 hb hb1 hκ hκ1

/-- Theorem 2(i) for the base order. -/
theorem baseDist_window {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ,
    IsLeast {t : ℕ | baseDist m a b t ≤ ε} T ∧
      |(T : ℝ) - ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) / Real.log (1 / |a + b - 1|)| ≤
        C * ((m + 1 : ℕ) : ℝ) := by
  have h0 : 0 < |a + b - 1| := abs_pos.2 hκ
  have hL := log_inv_pos hκ hκ1
  set L := Real.log (1 / |a + b - 1|) with hLdef
  have hκ2 : 0 < (a + b - 1) ^ 2 := sq_pos_of_ne_zero hκ
  -- the constants of (8)
  set c₁ := signMax a b / (a + b - 1) ^ 2 * |a + b - 1| ^ (-3 : ℝ) with hc₁
  set c₂ := signMin a b * (a + b - 1) ^ 2 * |a + b - 1| ^ (1 : ℝ) with hc₂
  have hc₂0 : 0 < c₂ := mul_pos (mul_pos (signMin_pos ha1 hb1) hκ2) (Real.rpow_pos_of_pos h0 _)
  have t1 : Tendsto (fun θ : ℝ => normalDist (c₁ * |a + b - 1| ^ θ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_atTop_of_base_lt_one _ (by linarith [abs_nonneg (a + b - 1)]) hκ1).const_mul c₁
    rw [mul_zero] at this
    have h2 := (normalDist_continuous.tendsto 0).comp this
    rwa [normalDist_zero] at h2
  have t2 : Tendsto (fun θ : ℝ => normalDist (c₂ * |a + b - 1| ^ (-θ))) atTop (𝓝 1) :=
    tendsto_normalDist.comp ((tendsto_rpow_neg hκ hκ1).const_mul_atTop hc₂0)
  obtain ⟨θ, hθ0, hθ1, hθ2⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((t1.eventually_lt_const
    (show 0 < ε / 2 by linarith)).and (t2.eventually_const_lt (show (1 + ε) / 2 < 1 by linarith)))).exists
  set e := min (ε / 2) ((1 - ε) / 2) / 2 with he
  have he0 : 0 < e := by
    have : 0 < min (ε / 2) ((1 - ε) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have he1 : e ≤ ε / 4 := by have := min_le_left (ε / 2) ((1 - ε) / 2); linarith
  have he2 : e ≤ (1 - ε) / 4 := by have := min_le_right (ε / 2) ((1 - ε) / 2); linarith
  obtain ⟨N, hN⟩ := startDist_profile ha ha1 hb hb1 hκ hκ1 he0
  have hϖ0 : 0 ≤ letterLaw a b true := (letterLaw_pos ha1 hb1 true).le
  have hϖ1 : letterLaw a b true ≤ 1 := by
    have h1 := letterLaw_sum (kappa_ne_one' ha1 hb1)
    have h2 := letterLaw_pos ha1 hb1 false
    linarith
  refine window_of_bounds hL hθ0 (fun m t => baseDist m a b t) (fun m hm => exists_baseDist_le hm ha ha1.le hb hb1.le
    hκ1 hε) (max N 1) (fun m hmN hm t ht => ?_) fun m hmN hm t ht => ?_
  · have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
    refine baseDist_le fun x => ?_
    have h1 := (abs_le.1 (hN m ((le_max_left _ _).trans hmN) hm x t)).2
    set J := ⌊centre a b x t⌋₊ with hJ
    have h2 := (biasSum_bounds ha ha1 hb hb1 hκ hm J (word x)).2
    have h3 : (t : ℝ) / m - 3 ≤ 2 * (J : ℝ) / m := by
      have b1 : centre a b x t < J + 1 := Nat.lt_floor_add_one _
      have b2 : (clock x : ℝ) ≤ m := by exact_mod_cast clock_le hm x
      unfold centre at b1
      have b3 : 0 ≤ letterLaw a b true * m := mul_nonneg hϖ0 hm0.le
      have b4 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [div_sub' hm0.ne', div_le_div_iff_of_pos_right hm0]
      linarith
    have h4 : Real.log m / L + θ ≤ t / m := by
      rw [le_div_iff₀ hm0]
      calc _ = m * Real.log m / L + θ * m := by ring
        _ ≤ t := ht
    have h5 : (m : ℝ) * |a + b - 1| ^ (2 * (J : ℝ) / m) ≤ |a + b - 1| ^ (-3 : ℝ) * |a + b - 1| ^ θ := by
      rw [← rpow_time hκ hκ1 hm θ, mul_left_comm, ← Real.rpow_add h0]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h0 hκ1.le ?_) hm0.le
      linarith
    have h6 : biasSum a b J (word x) ≤ c₁ * |a + b - 1| ^ θ := by
      refine h2.trans ?_
      rw [hc₁, mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 (div_pos (signMax_pos ha1 hb1) hκ2).le
    have h7 := normalDist_mono h6
    linarith
  · have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
    let x : State (m + 1) := fun _ => false
    refine lt_of_lt_of_le ?_ (startDist_le_baseDist a b x t)
    have h1 := (abs_le.1 (hN m ((le_max_left _ _).trans hmN) hm x t)).1
    set J := ⌊centre a b x t⌋₊ with hJ
    have h2 := (biasSum_bounds ha ha1 hb hb1 hκ hm J (word x)).1
    have h3 : 2 * (J : ℝ) / m ≤ (t : ℝ) / m + 1 := by
      have b1 : (J : ℝ) ≤ ((t : ℝ) + m) / 2 := by
        have b2 : (0 : ℝ) ≤ clock x := Nat.cast_nonneg _
        have b3 : letterLaw a b true * m ≤ 1 * m := mul_le_mul_of_nonneg_right hϖ1 hm0.le
        have b4 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
        have b5 : centre a b x t ≤ ((t : ℝ) + m) / 2 := by
          unfold centre
          linarith
        rcases le_total 0 (centre a b x t) with h | h
        · exact (Nat.floor_le h).trans b5
        · rw [hJ, Nat.floor_of_nonpos h, Nat.cast_zero]
          linarith
      rw [div_add' _ _ _ hm0.ne', div_le_div_iff_of_pos_right hm0]
      linarith
    have h4 : t / m ≤ Real.log m / L + -θ := by
      rw [div_le_iff₀ hm0]
      calc (t : ℝ) ≤ m * Real.log m / L - θ * m := ht
        _ = _ := by ring
    have h5 : |a + b - 1| ^ (1 : ℝ) * |a + b - 1| ^ (-θ) ≤ (m : ℝ) * |a + b - 1| ^ (2 * (J : ℝ) / m) := by
      rw [← rpow_time hκ hκ1 hm (-θ), mul_left_comm, ← Real.rpow_add h0]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h0 hκ1.le ?_) hm0.le
      linarith
    have h6 : c₂ * |a + b - 1| ^ (-θ) ≤ biasSum a b J (word x) := by
      refine le_trans ?_ h2
      rw [hc₂, mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 (mul_pos (signMin_pos ha1 hb1) hκ2).le
    have h7 := normalDist_mono h6
    linarith

end

end CutoffRuleCellularAutomatonDriven
