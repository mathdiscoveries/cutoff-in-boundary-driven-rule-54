/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Cutoff
public import CutoffRuleCellularAutomatonDriven.Absorbing
public import CutoffRuleCellularAutomatonDriven.Spectrum

/-!
# Comparison with the relaxation time

For a row of `n = m + 1 ≥ 2` cells, rates `a, b ∈ [0, 1]` and `κ = a + b - 1` with `0 < |κ| < 1`, the largest modulus
below `1` of an eigenvalue of the sweep is `|κ| ^ (1 / (2 m))`, by `sweep_diagonalizable`. The time in which its
powers fall by the factor `e` is `relaxationTime κ m = 2 m / log (1 / |κ|)`.
A time `T_n` within `C n` of `c n log n` has the limit `c log (1 / |κ|) / 2` when it is divided by `log n` times this number.
In the base order the limit is `1/2` for the cutoff time of two rates below `1`, and `1` for that of a rate equal to `1`. The rates
`(3/4, 3/4)` and `(1, 1/2)` have the same `κ = 1/2`, but for each `ε` in `(0, 1)` the ratio of their mixing
times tends to `2`.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

/-- The number `2 m / log (1 / |κ|)`. -/
noncomputable def relaxationTime (κ : ℝ) (m : ℕ) : ℝ := 2 * m / Real.log (1 / |κ|)

/-- The powers of the modulus `|κ| ^ (1 / (2 m))` decay like `exp (-t / t_rel)`. -/
theorem modulus_rpow {κ : ℝ} (hκ : κ ≠ 0) (hκ1 : |κ| < 1) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (|κ| ^ (1 / (2 * (m : ℝ)))) ^ t = Real.exp (-t / relaxationTime κ m) := by
  have h0 : 0 < |κ| := abs_pos.2 hκ
  have hl := log_inv_pos hκ hκ1
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [← Real.rpow_mul h0.le, Real.rpow_def_of_pos h0, relaxationTime]
  congr 1
  rw [one_div |κ|, Real.log_inv] at hl ⊢
  have : Real.log |κ| ≠ 0 := by linarith
  field_simp

/-- For `|κ| = 1` there is no eigenvalue of modulus below `1`, so there is no relaxation time to compare with. -/
theorem norm_eigenvalue_eq_one {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hκ : |a + b - 1| = 1) (σ : Equiv.Perm (Fin (m + 1))) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (complexKernel a b σ)) :
    ‖μ‖ = 1 := by
  have hab : a + b ≠ 1 := fun h => by rw [h, sub_self, abs_zero] at hκ; exact zero_ne_one hκ
  obtain ⟨j, -, hj⟩ := (diagonalizable_all_orders ha ha1 hb hb1 hab hm σ).2.1 μ hμ
  have h := congrArg norm hj
  rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, hκ, one_pow] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) (by omega)).1 h

theorem tendsto_div_mul_log {T : ℕ → ℝ} {c C : ℝ}
    (h : ∀ m : ℕ, 1 ≤ m → |T m - c * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))| ≤ C * ((m + 1 : ℕ) : ℝ)) :
    Tendsto (fun m : ℕ => T m / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) atTop (𝓝 c) := by
  have hlog : Tendsto (fun m : ℕ => Real.log ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h1 : Tendsto (fun m : ℕ => C / Real.log ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_gt_atTop 0] with m hm hl
  have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
  rw [Real.dist_eq, div_sub' (mul_pos hn hl).ne', abs_div, abs_of_pos (mul_pos hn hl), div_le_div_iff₀ (mul_pos hn hl) hl,
    mul_comm _ c]
  calc _ ≤ C * ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right (h m hm) hl.le
    _ = _ := by ring

/-- The cutoff time in units of `log n` times the relaxation time. -/
theorem tendsto_div_relaxation {κ : ℝ} (hκ : κ ≠ 0) (hκ1 : |κ| < 1) {T : ℕ → ℝ} {c C : ℝ}
    (h : ∀ m : ℕ, 1 ≤ m → |T m - c * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))| ≤ C * ((m + 1 : ℕ) : ℝ)) :
    Tendsto (fun m : ℕ => T m / (Real.log ((m + 1 : ℕ) : ℝ) * relaxationTime κ m)) atTop
      (𝓝 (c * Real.log (1 / |κ|) / 2)) := by
  have hl := log_inv_pos hκ hκ1
  have h1 : Tendsto (fun m : ℕ => 1 + 1 / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  have h2 := ((tendsto_div_mul_log h).mul h1).mul_const (Real.log (1 / |κ|) / 2)
  have e : c * (1 + 0) * (Real.log (1 / |κ|) / 2) = c * Real.log (1 / |κ|) / 2 := by ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
  have hll : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
  have e2 : 1 + 1 / (m : ℝ) = ((m + 1 : ℕ) : ℝ) / m := by push_cast; field_simp
  rw [e2, relaxationTime]
  field_simp

/-- Two rates below `1`: the mixing times are `(1/2 + o(1)) log n` relaxation times. -/
theorem mixing_two_rates {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (hκ : a + b - 1 ≠ 0)
    (hκ1 : |a + b - 1| < 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (T : ℕ → ℕ)
    (hT : ∀ m, 1 ≤ m → IsLeast {t : ℕ | baseDist m a b t ≤ ε} (T m)) :
    Tendsto (fun m : ℕ => (T m : ℝ) / (Real.log ((m + 1 : ℕ) : ℝ) * relaxationTime (a + b - 1) m)) atTop
      (𝓝 (1 / 2)) := by
  obtain ⟨C, hC⟩ := baseDist_window ha ha1 hb hb1 hκ hκ1 hε hε1
  have hl := log_inv_pos hκ hκ1
  have h := tendsto_div_relaxation hκ hκ1 (T := fun m => (T m : ℝ)) (c := 1 / Real.log (1 / |a + b - 1|)) (C := C)
    fun m hm => by
      obtain ⟨T', h1, h2⟩ := hC m hm
      rw [(hT m hm).unique h1]
      refine (le_of_eq ?_).trans h2
      congr 2
      ring
  rwa [one_div_mul_cancel hl.ne'] at h

/-- One rate equal to `1`: the mixing times are `(1 + o(1)) log n` relaxation times. -/
theorem mixing_absorbing {κ a b : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hab : (a = 1 ∧ b = κ) ∨ (a = κ ∧ b = 1)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (T : ℕ → ℕ) (hT : ∀ m, 1 ≤ m → IsLeast {t : ℕ | baseDist m a b t ≤ ε} (T m)) :
    Tendsto (fun m : ℕ => (T m : ℝ) / (Real.log ((m + 1 : ℕ) : ℝ) * relaxationTime κ m)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := baseDist_absorbing_window hκ0 hκ1 hab hε hε1
  have habs : |κ| = κ := abs_of_pos hκ0
  have hκ1' : |κ| < 1 := by rwa [habs]
  have hl := log_inv_pos hκ0.ne' hκ1'
  have h := tendsto_div_relaxation hκ0.ne' hκ1' (T := fun m => (T m : ℝ)) (c := 2 / Real.log (1 / |κ|)) (C := C)
    fun m hm => by
      obtain ⟨T', h1, h2⟩ := hC m hm
      rw [(hT m hm).unique h1]
      refine (le_of_eq ?_).trans h2
      rw [habs]
      congr 2
      ring
  rwa [div_mul_cancel₀ _ hl.ne', div_self two_ne_zero] at h

/-- The rates `(3/4, 3/4)` and `(1, 1/2)` have the same `κ`, and the ratio of the mixing times tends to `2`. -/
theorem same_relaxation_different_cutoff {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (T T' : ℕ → ℕ)
    (hT : ∀ m, 1 ≤ m → IsLeast {t : ℕ | baseDist m (3 / 4) (3 / 4) t ≤ ε} (T m))
    (hT' : ∀ m, 1 ≤ m → IsLeast {t : ℕ | baseDist m 1 (1 / 2) t ≤ ε} (T' m)) :
    (3 / 4 + 3 / 4 - 1 : ℝ) = 1 + 1 / 2 - 1 ∧ Tendsto (fun m : ℕ => (T' m : ℝ) / T m) atTop (𝓝 2) := by
  refine ⟨by norm_num, ?_⟩
  have h1 := mixing_two_rates (a := 3 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [abs_lt]) hε hε1 T hT
  have h2 := mixing_absorbing (κ := 1 / 2) (a := 1) (b := 1 / 2) (by norm_num) (by norm_num) (Or.inl ⟨rfl, rfl⟩) hε hε1
    T' hT'
  rw [show (3 / 4 + 3 / 4 - 1 : ℝ) = 1 / 2 by norm_num] at h1
  have h3 := h2.div h1 (by norm_num)
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hll : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
  have hr : 0 < relaxationTime (1 / 2) m := by
    have := log_inv_pos (κ := 1 / 2) (by norm_num) (by norm_num [abs_lt])
    unfold relaxationTime
    positivity
  exact div_div_div_cancel_right₀ (mul_pos hll hr).ne' _ _

/-- The example with `a = 1`, `b = 1/2`: from the start with all letters `1` and `ρ = 1` the chain is still far from
equilibrium at the time `⌊1.5 m log₂ m⌋`. -/
theorem late_example (x : ∀ m : ℕ, State (m + 1)) (hx : ∀ m, 1 ≤ m → word (x m) = (fun _ => true) ∧ rho (x m) = 1) :
    Tendsto (fun m : ℕ => rateStartDist 1 (1 / 2) (baseOrder m) (Equiv.refl _) (x m)
      ⌊(3 / 2 : ℝ) * m * (Real.log m / Real.log 2)⌋₊) atTop (𝓝 1) := by
  have hab : ((1 : ℝ) = 1 ∧ (1 / 2 : ℝ) = 1 / 2) ∨ ((1 : ℝ) = 1 / 2 ∧ (1 / 2 : ℝ) = 1) := Or.inl ⟨rfl, rfl⟩
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨ha, ha1, hb, hb1, hκ⟩ := absorbing_range h0 h1 hab
  have hu : IsAbsorbing 1 (1 / 2) false := by constructor <;> norm_num [letterLaw]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgrow : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (Real.rpow_pos_of_pos h0 _)
  have hlow : Tendsto (fun m : ℕ => 1 - Real.exp (-((m : ℝ) ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)))) atTop
      (𝓝 (1 - 0)) := tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp hgrow)
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
    refine le_trans ?_ (le_startDist_absorbing h0 h1 hab hm hu (by simpa using (hx m hm).1) _)
    refine sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg ?_)) 1
    set t := ⌊(3 / 2 : ℝ) * m * (Real.log m / Real.log 2)⌋₊ with ht
    have hlm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
    have h2 : (t : ℝ) ≤ (3 / 2 : ℝ) * m * (Real.log m / Real.log 2) := Nat.floor_le (by positivity)
    have h3 : (t : ℝ) / (2 * m) ≤ 3 / 4 * (Real.log m / Real.log 2) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h4 : (1 / 2 : ℝ) ^ (3 / 4 * (Real.log m / Real.log 2)) = (m : ℝ) ^ (-(3 / 4) : ℝ) := by
      rw [Real.rpow_def_of_pos h0, Real.rpow_def_of_pos hm0, one_div, Real.log_inv]
      congr 1
      field_simp
    have h5 : (m : ℝ) ^ (1 / 4 : ℝ) = m * (m : ℝ) ^ (-(3 / 4) : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm0]
      norm_num
    rw [h5, ← h4, mul_assoc, ← Real.rpow_add h0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by linarith)) hm0.le
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact startDist_le_one hm ha ha1 hb hb1 hκ _ _

end CutoffRuleCellularAutomatonDriven
