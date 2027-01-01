/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The error function and a normal mean

For `S ≥ 0` the number `normalDist S = erf (√(S / 8))` is the mean of `max (1 - exp v) 0` under the normal law with mean
`-S / 2` and variance `S`. The file also has the bounds for `erf` that the later files use.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace CutoffRuleCellularAutomatonDriven

/-! ## The error function -/

theorem erf_integrable (a b : ℝ) : IntervalIntegrable (fun v : ℝ => Real.exp (-v ^ 2)) volume a b :=
  (by fun_prop : Continuous fun v : ℝ => Real.exp (-v ^ 2)).intervalIntegrable a b

theorem erf_sub (s s' : ℝ) : erf s' - erf s = 2 / √Real.pi * ∫ v in s..s', Real.exp (-v ^ 2) := by
  unfold erf
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left (erf_integrable _ _) (erf_integrable _ _)]

theorem erf_mono : Monotone erf := fun s s' h => by
  have h1 := erf_sub s s'
  have h2 : 0 ≤ ∫ v in s..s', Real.exp (-v ^ 2) :=
    intervalIntegral.integral_nonneg h fun _ _ => (Real.exp_pos _).le
  have h3 : 0 ≤ 2 / √Real.pi := by positivity
  nlinarith [mul_nonneg h3 h2]

theorem erf_strictMono : StrictMono erf := fun s s' h => by
  have h1 : 0 < ∫ v in s..s', Real.exp (-v ^ 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos (erf_integrable s s') (fun _ => Real.exp_pos _) h
  have h2 : 0 < 2 / √Real.pi := div_pos two_pos (Real.sqrt_pos.2 Real.pi_pos)
  have h3 := mul_pos h2 h1
  rw [← erf_sub] at h3
  linarith

theorem erf_zero : erf 0 = 0 := by simp [erf]

theorem erf_continuous : Continuous erf :=
  continuous_const.mul (intervalIntegral.continuous_primitive (fun a b => erf_integrable a b) 0)

theorem tendsto_erf : Tendsto erf atTop (𝓝 1) := by
  have h0 : IntegrableOn (fun v : ℝ => Real.exp (-v ^ 2)) (Set.Ioi 0) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi 0)
    simpa using this
  have h1 := (intervalIntegral_tendsto_integral_Ioi 0 h0 tendsto_id).const_mul (2 / √Real.pi)
  have h2 : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v ^ 2) = √Real.pi / 2 := by
    have := integral_gaussian_Ioi 1
    simpa using this
  have h3 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [h2, show 2 / √Real.pi * (√Real.pi / 2) = 1 by field_simp] at h1
  exact h1

theorem erf_le_one (s : ℝ) : erf s ≤ 1 := erf_mono.ge_of_tendsto tendsto_erf s

/-- The function `ψ(S) = erf (√(S / 8))` of the written proof. -/
noncomputable def normalDist (S : ℝ) : ℝ := erf (√(S / 8))

theorem normalDist_lt {S S' : ℝ} (h0 : 0 ≤ S) (h : S < S') : normalDist S < normalDist S' :=
  erf_strictMono (Real.sqrt_lt_sqrt (by positivity) (by linarith))

theorem normalDist_mono : Monotone normalDist := fun _ _ h =>
  erf_mono (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h (by norm_num)))

theorem normalDist_continuous : Continuous normalDist :=
  erf_continuous.comp (Real.continuous_sqrt.comp (continuous_id.div_const 8))

theorem normalDist_zero : normalDist 0 = 0 := by simp [normalDist, erf_zero]

theorem normalDist_nonneg (S : ℝ) : 0 ≤ normalDist S := erf_zero ▸ erf_mono (Real.sqrt_nonneg _)

theorem normalDist_le_one (S : ℝ) : normalDist S ≤ 1 := erf_le_one _

theorem tendsto_normalDist : Tendsto normalDist atTop (𝓝 1) :=
  tendsto_erf.comp (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by norm_num)))

/-- This replaces the uniform continuity of `v ↦ ψ(exp v)` in the proof of Proposition 7. -/
theorem normalDist_ratio {S S' η : ℝ} (hη : 0 ≤ η) (h : S ≤ (1 + η) * S') :
    normalDist S ≤ normalDist S' + η := by
  refine (normalDist_mono h).trans ?_
  set s := √(S' / 8) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have e1 : √((1 + η) * S' / 8) = √(1 + η) * s := by
    rw [mul_div_assoc, Real.sqrt_mul (by linarith)]
  have h1 : √(1 + η) ≤ 1 + η / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1' : 1 ≤ √(1 + η) := by
    rw [Real.one_le_sqrt]; linarith
  have h2 : s ≤ √(1 + η) * s := le_mul_of_one_le_left hs0 h1'
  have h3 : ∫ v in s..√(1 + η) * s, Real.exp (-v ^ 2) ≤ (√(1 + η) * s - s) * Real.exp (-s ^ 2) := by
    have := intervalIntegral.integral_mono_on h2 (erf_integrable _ _) (intervalIntegrable_const (c := Real.exp (-s ^ 2)))
      fun v hv => Real.exp_le_exp.2 (neg_le_neg (pow_le_pow_left₀ hs0 hv.1 2))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have h4 : s * Real.exp (-s ^ 2) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (s ^ 2), sq_nonneg (s - 1)]
  have h5 : (√(1 + η) * s - s) * Real.exp (-s ^ 2) ≤ η / 2 := by
    calc _ = (√(1 + η) - 1) * (s * Real.exp (-s ^ 2)) := by ring
      _ ≤ (√(1 + η) - 1) * 1 := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ ≤ _ := by linarith
  have h6 : 2 / √Real.pi ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]
    have : 1 ≤ √Real.pi := by rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
    linarith
  have h7 := erf_sub s (√(1 + η) * s)
  have h8 : 2 / √Real.pi * ∫ v in s..√(1 + η) * s, Real.exp (-v ^ 2) ≤ 2 * (η / 2) :=
    mul_le_mul h6 (h3.trans h5) (intervalIntegral.integral_nonneg h2 fun _ _ => (Real.exp_pos _).le) (by norm_num)
  unfold normalDist
  rw [e1]
  linarith

/-! ## The normal law -/

/-- The mean of `max (1 - exp v) 0` under the normal law with mean `-S / 2` and variance `S`. -/
theorem integral_normal (S : ℝ≥0) :
    ∫ v, max (1 - Real.exp v) 0 ∂(gaussianReal (-(S : ℝ) / 2) S) = normalDist S := by
  by_cases hS : S = 0
  · subst hS
    simp [normalDist_zero]
  have hS0 : (0 : ℝ) < S := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hS)
  set c : ℝ := (√(2 * Real.pi * S))⁻¹ with hc
  let g : ℝ → ℝ := fun u => c * Real.exp (-u ^ 2 / (2 * S))
  have hg : Integrable g := by
    have := (integrable_exp_neg_mul_sq (b := (2 * (S : ℝ))⁻¹) (by positivity)).const_mul c
    refine this.congr (Eventually.of_forall fun u => ?_)
    change c * _ = c * _
    congr 2
    field_simp
  rw [integral_gaussianReal_eq_integral_smul hS]
  have e1 : ∀ v, gaussianPDFReal (-(S : ℝ) / 2) S v • max (1 - Real.exp v) 0 =
      (Set.Iic (0 : ℝ)).indicator (fun v => g (v + S / 2) - g (v - S / 2)) v := by
    intro v
    have e2 : gaussianPDFReal (-(S : ℝ) / 2) S v = g (v + S / 2) := by
      change c * _ = c * _
      congr 3
      ring
    have e3 : g (v - S / 2) = g (v + S / 2) * Real.exp v := by
      change c * _ = c * _ * _
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      field_simp
      ring
    rw [e2, smul_eq_mul]
    by_cases hv : v ≤ 0
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 hv), e3, max_eq_left (by linarith [Real.exp_le_one_iff.2 hv])]
      ring
    · rw [Set.indicator_of_notMem (by simpa using hv), max_eq_right, mul_zero]
      linarith [Real.one_lt_exp_iff.2 (not_le.1 hv)]
  simp only [e1]
  have hshift : ∀ d : ℝ, ∫ v in Set.Iic (0 : ℝ), g (v + d) = ∫ v in Set.Iic d, g v := by
    intro d
    have := (measurePreserving_add_right volume d).setIntegral_preimage_emb
      (measurableEmbedding_addRight d) g (Set.Iic d)
    rw [← this]
    congr 2
    ext v
    simp
  rw [integral_indicator measurableSet_Iic, integral_sub (hg.comp_add_right _).integrableOn
    (hg.comp_sub_right _).integrableOn]
  simp only [sub_eq_add_neg _ ((S : ℝ) / 2), hshift]
  rw [intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn]
  have hint : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have hsym : ∫ v in -((S : ℝ) / 2)..0, g v = ∫ v in (0 : ℝ)..S / 2, g v := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := (S : ℝ) / 2) g
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun v _ => ?_
    change c * _ = c * _
    rw [neg_sq]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ 0) (hint 0 _), hsym]
  set d : ℝ := √(2 * S) with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hdd : d ^ 2 = 2 * S := Real.sq_sqrt (by positivity)
  have e4 : √((S : ℝ) / 8) * d = S / 2 := by
    rw [hd, ← Real.sqrt_mul (by positivity), show (S : ℝ) / 8 * (2 * S) = (S / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have e5 : ∫ v in (0 : ℝ)..S / 2, g v = c * d * ∫ v in (0 : ℝ)..√((S : ℝ) / 8), Real.exp (-v ^ 2) := by
    have := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := √((S : ℝ) / 8)) g d
    rw [zero_mul, e4] at this
    have h9 : ∫ v in (0 : ℝ)..√((S : ℝ) / 8), g (v * d) =
        c * ∫ v in (0 : ℝ)..√((S : ℝ) / 8), Real.exp (-v ^ 2) := by
      rw [← intervalIntegral.integral_const_mul c (fun v : ℝ => Real.exp (-v ^ 2))]
      refine intervalIntegral.integral_congr fun v _ => ?_
      change c * _ = c * _
      congr 2
      rw [mul_pow, hdd]
      field_simp
    rw [← this, smul_eq_mul, h9]
    ring
  have e6 : c * d = 1 / √Real.pi := by
    rw [hc, show 2 * Real.pi * (S : ℝ) = 2 * S * Real.pi by ring, Real.sqrt_mul (by positivity), ← hd, mul_inv]
    field_simp
  rw [e5, e6]
  unfold normalDist erf
  ring

end CutoffRuleCellularAutomatonDriven
