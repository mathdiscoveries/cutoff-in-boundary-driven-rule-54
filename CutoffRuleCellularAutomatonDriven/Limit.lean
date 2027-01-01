/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Normal
public import CutoffRuleCellularAutomatonDriven.Tails
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The limit of the distance for small letters

Let `q` be a law on the two bits and `φ` a function on them with mean `0` and second moment `1`. For real numbers
`β_1, …, β_m` the product density `Π (1 + β_i φ(W_i))` with respect to the product law is compared with `1`. Along a sequence
of such lists with `max |β_i| → 0` and `Σ β_i ^ 2 → S`, the distance `densityDist` tends to `normalDist S`. The proof takes the
limit of the characteristic functions of the logarithm of the density and uses Lévy's convergence theorem.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace CutoffRuleCellularAutomatonDriven

/-- The mean of `exp (i ξ log (1 + β φ))` under the law `q`, with Lean's real logarithm. If `1 + β φ > 0`, this is the mean
of `(1 + β φ) ^ (i ξ)`. -/
noncomputable def letterMean (q φ : Bool → ℝ) (ξ β : ℝ) : ℂ :=
  ∑ w, (q w : ℂ) * Complex.exp (ξ * (Real.log (1 + β * φ w) : ℝ) * Complex.I)

/-- The factor `exp (-(ξ ^ 2 + i ξ) β ^ 2 / 2)` that takes the place of `letterMean`. -/
noncomputable def normalFactor (ξ β : ℝ) : ℂ := Complex.exp (-((ξ : ℂ) ^ 2 + ξ * Complex.I) * (β : ℂ) ^ 2 / 2)

theorem hasDerivAt_letter (ξ f β : ℝ) (h : 1 + β * f ≠ 0) :
    HasDerivAt (fun β : ℝ => Complex.exp (ξ * (Real.log (1 + β * f) : ℝ) * Complex.I))
      (((1 + β * f)⁻¹ : ℝ) * (f * ξ * Complex.I) * Complex.exp (ξ * (Real.log (1 + β * f) : ℝ) * Complex.I)) β := by
  have h1 : HasDerivAt (fun β : ℝ => 1 + β * f) f β := by
    simpa using ((hasDerivAt_id β).mul_const f).const_add 1
  have h2 := (h1.log h).ofReal_comp
  have h3 := ((h2.const_mul (ξ : ℂ)).mul_const Complex.I).cexp
  refine h3.congr_deriv ?_
  push_cast
  ring

theorem hasDerivAt_normalFactor (ξ β : ℝ) :
    HasDerivAt (normalFactor ξ) (-((ξ : ℂ) ^ 2 + ξ * Complex.I) * β * normalFactor ξ β) β := by
  have h1 : HasDerivAt (fun β : ℝ => (β : ℂ) ^ 2) (2 * β) β := by
    have := (hasDerivAt_id β).ofReal_comp.fun_pow 2
    simpa using this
  have h2 := ((h1.const_mul (-((ξ : ℂ) ^ 2 + ξ * Complex.I))).div_const 2).cexp
  refine h2.congr_deriv ?_
  unfold normalFactor
  ring

/-- The expansion `E (1 + β φ) ^ (i ξ) = 1 - (ξ ^ 2 + i ξ) β ^ 2 / 2 + o(β ^ 2)`. -/
theorem letterMean_sub (q φ : Bool → ℝ) (h0 : ∑ w, q w * φ w = 0) (h1 : ∑ w, q w = 1) (h2 : ∑ w, q w * φ w ^ 2 = 1)
    (ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ β : ℝ, |β| ≤ δ → ‖letterMean q φ ξ β - normalFactor ξ β‖ ≤ ε * β ^ 2 := by
  let E : Bool → ℝ → ℂ := fun w β => Complex.exp (ξ * (Real.log (1 + β * φ w) : ℝ) * Complex.I)
  let F' : ℝ → ℂ := fun β => ∑ w, (q w : ℂ) * (((1 + β * φ w)⁻¹ : ℝ) * (φ w * ξ * Complex.I) * E w β) -
    -((ξ : ℂ) ^ 2 + ξ * Complex.I) * β * normalFactor ξ β
  have hne : ∀ᶠ β : ℝ in 𝓝 0, ∀ w, 1 + β * φ w ≠ 0 := by
    refine eventually_all.2 fun w => ?_
    have : Tendsto (fun β : ℝ => 1 + β * φ w) (𝓝 0) (𝓝 (1 + 0 * φ w)) := by
      exact (Continuous.tendsto (by fun_prop) 0)
    exact this.eventually_ne (by simp)
  have hF : ∀ β, (∀ w, 1 + β * φ w ≠ 0) →
      HasDerivAt (fun β => letterMean q φ ξ β - normalFactor ξ β) (F' β) β := by
    intro β hβ
    refine HasDerivAt.sub ?_ (hasDerivAt_normalFactor ξ β)
    unfold letterMean
    exact HasDerivAt.fun_sum fun w _ => (hasDerivAt_letter ξ (φ w) β (hβ w)).const_mul (q w : ℂ)
  have hF'0 : F' 0 = 0 := by
    have h0' : (q true : ℂ) * φ true + q false * φ false = 0 := by
      rw [Fintype.sum_bool] at h0
      exact_mod_cast h0
    simp only [F', E, Fintype.sum_bool]
    simp only [zero_mul, add_zero, inv_one, Complex.ofReal_one, one_mul, Real.log_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, sub_zero]
    linear_combination (ξ * Complex.I) * h0'
  have hF'd : HasDerivAt F' 0 0 := by
    have hE0 : ∀ w, E w 0 = 1 := fun w => by simp [E]
    have a1 : ∀ w, HasDerivAt (fun β : ℝ => (((1 + β * φ w)⁻¹ : ℝ) : ℂ)) (-(φ w : ℂ)) 0 := by
      intro w
      have b1 : HasDerivAt (fun β : ℝ => 1 + β * φ w) (φ w) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (φ w)).const_add 1
      have b2 := (b1.inv (by simp)).ofReal_comp
      refine b2.congr_deriv ?_
      simp
    have a2 : ∀ w, HasDerivAt (fun β : ℝ => (q w : ℂ) * (((1 + β * φ w)⁻¹ : ℝ) * (φ w * ξ * Complex.I) * E w β))
        ((q w : ℂ) * (-(φ w : ℂ) * (φ w * ξ * Complex.I) + (φ w * ξ * Complex.I) * (φ w * ξ * Complex.I))) 0 := by
      intro w
      have b3 := hasDerivAt_letter ξ (φ w) 0 (by simp)
      have b4 := (((a1 w).mul_const ((φ w : ℂ) * ξ * Complex.I)).mul b3).const_mul (q w : ℂ)
      refine b4.congr_deriv ?_
      simp
    have a3 : HasDerivAt (fun β : ℝ => -((ξ : ℂ) ^ 2 + ξ * Complex.I) * β * normalFactor ξ β)
        (-((ξ : ℂ) ^ 2 + ξ * Complex.I)) 0 := by
      have b5 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-((ξ : ℂ) ^ 2 + ξ * Complex.I))).mul
        (hasDerivAt_normalFactor ξ 0)
      refine b5.congr_deriv ?_
      simp [normalFactor]
    have a4 := (HasDerivAt.fun_sum fun w (_ : w ∈ Finset.univ) => a2 w).sub a3
    refine a4.congr_deriv ?_
    have h2' : (q true : ℂ) * φ true ^ 2 + q false * φ false ^ 2 = 1 := by
      rw [Fintype.sum_bool] at h2
      exact_mod_cast h2
    rw [Fintype.sum_bool]
    linear_combination (-(ξ : ℂ) * Complex.I + (ξ : ℂ) ^ 2 * Complex.I ^ 2) * h2' + (ξ : ℂ) ^ 2 * Complex.I_sq
  have hlit := hF'd.isLittleO
  simp only [hF'0, sub_zero, smul_zero] at hlit
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hlit.def hε).and hne)
  refine ⟨δ / 2, by positivity, fun β hβ => ?_⟩
  have hsub : ∀ x ∈ Metric.closedBall (0 : ℝ) |β|, x ∈ Metric.ball (0 : ℝ) δ := fun x hx => by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith
  have := (convex_closedBall (0 : ℝ) |β|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun β => letterMean q φ ξ β - normalFactor ξ β) (f' := F') (C := ε * |β|)
    (fun x hx => (hF x (hball x (hsub x hx)).2).hasDerivWithinAt) (fun x hx => by
      refine (hball x (hsub x hx)).1.trans ?_
      rw [mem_closedBall_zero_iff] at hx
      exact mul_le_mul_of_nonneg_left hx hε.le)
    (x := 0) (y := β) (by simp) (by simp)
  have h00 : letterMean q φ ξ 0 - normalFactor ξ 0 = 0 := by
    have h1' : (q true : ℂ) + q false = 1 := by
      rw [Fintype.sum_bool] at h1
      exact_mod_cast h1
    simp [letterMean, normalFactor, h1']
  rw [h00, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at this
  exact this

theorem norm_prod_sub {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have h2 : ‖∏ j ∈ s, f j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := hg i (Finset.mem_insert_self i s)
    calc _ = ‖(f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j)‖ := by ring_nf
      _ ≤ ‖f i - g i‖ * ‖∏ j ∈ s, f j‖ + ‖g i‖ * ‖∏ j ∈ s, f j - ∏ j ∈ s, g j‖ := by
        rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖f i - g i‖ * 1 + 1 * ‖∏ j ∈ s, f j - ∏ j ∈ s, g j‖ := by gcongr
      _ ≤ _ := by linarith

theorem norm_letterMean_le (q φ : Bool → ℝ) (hq : ∀ w, 0 ≤ q w) (h1 : ∑ w, q w = 1) (ξ β : ℝ) :
    ‖letterMean q φ ξ β‖ ≤ 1 := by
  unfold letterMean
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [← h1]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hq w)]

theorem norm_normalFactor_le (ξ β : ℝ) : ‖normalFactor ξ β‖ ≤ 1 := by
  unfold normalFactor
  have e : -((ξ : ℂ) ^ 2 + ξ * Complex.I) * (β : ℂ) ^ 2 / 2 =
      ((-(ξ ^ 2 * β ^ 2 / 2) : ℝ) : ℂ) + ((-(ξ * β ^ 2 / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have : 0 ≤ ξ ^ 2 * β ^ 2 / 2 := by positivity
  linarith

/-! ## The law of the logarithm of the density -/

/-- The law of `Σ log (1 + β_i φ(W_i))` when the letters `W_i` are independent with law `q`. -/
noncomputable def logLaw (q φ : Bool → ℝ) {m : ℕ} (β : Fin m → ℝ) : Measure ℝ :=
  ∑ W : Fin m → Bool, ENNReal.ofReal (∏ i, q (W i)) • Measure.dirac (∑ i, Real.log (1 + β i * φ (W i)))

theorem isProbabilityMeasure_logLaw (q φ : Bool → ℝ) (hq : ∀ w, 0 ≤ q w) (h1 : ∑ w, q w = 1) {m : ℕ} (β : Fin m → ℝ) :
    IsProbabilityMeasure (logLaw q φ β) := by
  constructor
  unfold logLaw
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun W _ => Finset.prod_nonneg fun i _ => hq _,
    sum_words fun _ w => q w]
  simp only [h1, Finset.prod_const_one, ENNReal.ofReal_one]

theorem integral_logLaw {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (q φ : Bool → ℝ)
    (hq : ∀ w, 0 ≤ q w) {m : ℕ} (β : Fin m → ℝ) (f : ℝ → G) :
    ∫ v, f v ∂(logLaw q φ β) = ∑ W : Fin m → Bool, (∏ i, q (W i)) • f (∑ i, Real.log (1 + β i * φ (W i))) := by
  unfold logLaw
  rw [integral_finsetSum_measure fun W _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hq _)]

theorem sum_words_complex {m : ℕ} (f : Fin m → Bool → ℂ) : ∑ W : Fin m → Bool, ∏ i, f i (W i) = ∏ i, ∑ w, f i w := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem charFun_logLaw (q φ : Bool → ℝ) (hq : ∀ w, 0 ≤ q w) {m : ℕ} (β : Fin m → ℝ) (ξ : ℝ) :
    charFun (logLaw q φ β) ξ = ∏ i, letterMean q φ ξ (β i) := by
  rw [charFun_apply_real, integral_logLaw q φ hq]
  unfold letterMean
  rw [← sum_words_complex fun i w => (q w : ℂ) * Complex.exp (ξ * (Real.log (1 + β i * φ w) : ℝ) * Complex.I)]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Complex.real_smul]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

/-- The distance of the product density `Π (1 + β_i φ(W_i))` from `1` under the product law. -/
noncomputable def densityDist (q φ : Bool → ℝ) {m : ℕ} (β : Fin m → ℝ) : ℝ :=
  ∑ W : Fin m → Bool, max (∏ i, q (W i) - ∏ i, (q (W i) * (1 + β i * φ (W i)))) 0

theorem densityDist_eq (q φ : Bool → ℝ) (hq : ∀ w, 0 ≤ q w) {m : ℕ} (β : Fin m → ℝ)
    (hβ : ∀ i w, 0 < 1 + β i * φ w) :
    densityDist q φ β = ∫ v, max (1 - Real.exp v) 0 ∂(logLaw q φ β) := by
  rw [integral_logLaw q φ hq]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [smul_eq_mul, mul_max_of_nonneg _ _ (Finset.prod_nonneg fun i _ => hq _), mul_zero, mul_sub, mul_one, Real.exp_sum,
    Finset.prod_mul_distrib]
  congr 3
  exact Finset.prod_congr rfl fun i _ => (Real.exp_log (hβ i _)).symm

theorem tendsto_densityDist (q φ : Bool → ℝ) (hq : ∀ w, 0 ≤ q w) (h1 : ∑ w, q w = 1) (h0 : ∑ w, q w * φ w = 0)
    (h2 : ∑ w, q w * φ w ^ 2 = 1) (M : ℕ → ℕ) (β : ∀ k, Fin (M k) → ℝ) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hβ : ∀ k i, |β k i| ≤ δ k) {S : ℝ} (hS : Tendsto (fun k => ∑ i, β k i ^ 2) atTop (𝓝 S)) :
    Tendsto (fun k => densityDist q φ (β k)) atTop (𝓝 (normalDist S)) := by
  have hS0 : 0 ≤ S := ge_of_tendsto' hS fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let S' : ℝ≥0 := ⟨S, hS0⟩
  have hprob : ∀ k, IsProbabilityMeasure (logLaw q φ (β k)) := fun k => isProbabilityMeasure_logLaw q φ hq h1 _
  let μ : ℕ → ProbabilityMeasure ℝ := fun k => ⟨logLaw q φ (β k), hprob k⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨gaussianReal (-(S' : ℝ) / 2) S', inferInstance⟩
  have hlim : Tendsto μ atTop (𝓝 μ₀) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro ξ
    change Tendsto (fun k => charFun (logLaw q φ (β k)) ξ) atTop (𝓝 (charFun (gaussianReal (-(S' : ℝ) / 2) S') ξ))
    simp only [charFun_logLaw q φ hq, charFun_gaussianReal]
    have c1 : Tendsto (fun k => ∏ i, normalFactor ξ (β k i)) atTop
        (𝓝 (Complex.exp (ξ * ((-(S' : ℝ) / 2 : ℝ) : ℂ) * Complex.I - S' * ξ ^ 2 / 2))) := by
      have d1 : ∀ k, ∏ i, normalFactor ξ (β k i) =
          Complex.exp (-((ξ : ℂ) ^ 2 + ξ * Complex.I) * ((∑ i, β k i ^ 2 : ℝ) : ℂ) / 2) := by
        intro k
        unfold normalFactor
        rw [← Complex.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
        push_cast
        rfl
      simp only [d1]
      have d2 : Tendsto (fun k => -((ξ : ℂ) ^ 2 + ξ * Complex.I) * ((∑ i, β k i ^ 2 : ℝ) : ℂ) / 2) atTop
          (𝓝 (-((ξ : ℂ) ^ 2 + ξ * Complex.I) * (S : ℂ) / 2)) :=
        (((Complex.continuous_ofReal.tendsto S).comp hS).const_mul _).div_const 2
      have d3 := (Complex.continuous_exp.tendsto _).comp d2
      have d4 : -((ξ : ℂ) ^ 2 + ξ * Complex.I) * (S : ℂ) / 2 =
          (ξ : ℂ) * ((-(S' : ℝ) / 2 : ℝ) : ℂ) * Complex.I - ((S' : ℝ) : ℂ) * ξ ^ 2 / 2 := by
        change _ = (ξ : ℂ) * ((-S / 2 : ℝ) : ℂ) * Complex.I - (S : ℂ) * ξ ^ 2 / 2
        push_cast
        ring
      rw [d4] at d3
      exact d3
    have c2 : Tendsto (fun k => ∏ i, letterMean q φ ξ (β k i) - ∏ i, normalFactor ξ (β k i)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨d, hd, hdb⟩ := letterMean_sub q φ h0 h1 h2 ξ (ε := ε / (2 * (S + 1))) (by positivity)
      have e1 : ∀ᶠ k in atTop, δ k < d := hδ.eventually_lt_const hd
      have e2 : ∀ᶠ k in atTop, ∑ i, β k i ^ 2 < S + 1 := hS.eventually_lt_const (by linarith)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and e2)
      refine ⟨N, fun k hk => ?_⟩
      obtain ⟨f1, f2⟩ := hN k hk
      rw [dist_zero_right]
      calc _ ≤ ∑ i, ‖letterMean q φ ξ (β k i) - normalFactor ξ (β k i)‖ :=
            norm_prod_sub _ _ _ (fun i _ => norm_letterMean_le q φ hq h1 ξ _) fun i _ => norm_normalFactor_le ξ _
        _ ≤ ∑ i, ε / (2 * (S + 1)) * β k i ^ 2 := Finset.sum_le_sum fun i _ => hdb _ ((hβ k i).trans f1.le)
        _ = ε / (2 * (S + 1)) * ∑ i, β k i ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ε / (2 * (S + 1)) * (S + 1) := by gcongr
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    simpa using c2.add c1
  have hf : Continuous fun v : ℝ => max (1 - Real.exp v) 0 := by fun_prop
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ hf 1 fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [Real.exp_pos v]) zero_le_one
  have h3 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) f
  change Tendsto (fun k => ∫ v, max (1 - Real.exp v) 0 ∂(logLaw q φ (β k))) atTop
    (𝓝 (∫ v, max (1 - Real.exp v) 0 ∂(gaussianReal (-(S' : ℝ) / 2) S'))) at h3
  rw [integral_normal] at h3
  refine h3.congr' ?_
  have hw : ∀ w, ∀ᶠ k in atTop, δ k * |φ w| < 1 := fun w => by
    have := hδ.mul_const |φ w|
    rw [zero_mul] at this
    exact this.eventually_lt_const one_pos
  filter_upwards [eventually_all.2 hw] with k hk
  refine (densityDist_eq q φ hq (β k) fun i w => ?_).symm
  have g1 : |β k i * φ w| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hβ k i) (abs_nonneg _)).trans_lt (hk w)
  linarith [(abs_lt.1 g1).1]

end CutoffRuleCellularAutomatonDriven
