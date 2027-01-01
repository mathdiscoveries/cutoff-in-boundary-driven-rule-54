/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Comparison
public import CutoffRuleCellularAutomatonDriven.Tails
public import Mathlib.Probability.Moments.SubGaussian

/-!
# The comparison inequalities with exponential errors

The powers of the matrix `wordStep` of the word process are given by the products `wordKernel`, so `wordDistance` is the
distance `wordDist` of `Comparison` if `a + b - 1 ≠ 1`. Hoeffding's lemma bounds the exponential moments of one centred letter.
For words of `m ≥ 1` letters with the product law, for rates `a, b ≤ 1` with `a + b - 1 ≠ 1`, this bounds the weight of the
words whose sum `W_1 + ⋯ + W_(m-1)` lies on one side of its mean, at a distance of at least `r ≥ 0`, by `exp (-2 r ^ 2 / m)`.
A word belongs to at most two states of a parity class. These facts turn the weights in `Comparison` into the errors
of Corollary 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace CutoffRuleCellularAutomatonDriven

variable {m : ℕ}

/-! ## The word process as a Markov chain -/

theorem wordStep_eq (a b : ℝ) (u w : Fin m → Bool) : wordStep a b u w = wordKernel a b 1 u w := by
  unfold wordStep wordKernel
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := i.isLt
  by_cases h : i.val + 1 < m
  · have e1 : (1 + i.val) / m = 0 := Nat.div_eq_of_lt (by omega)
    have e2 : cyclicIndex 1 i = ⟨i.val + 1, h⟩ := Fin.ext (by
      simp only [cyclicIndex]
      rw [Nat.mod_eq_of_lt (by omega), add_comm])
    rw [dite_eq_left h, e1, e2, pow_zero, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  · have e0 : 1 + i.val = m := by omega
    have e1 : (1 + i.val) / m = 1 := by rw [e0]; exact Nat.div_self i.pos
    have e2 : cyclicIndex 1 i = ⟨0, i.pos⟩ := Fin.ext (by simp only [cyclicIndex]; rw [e0, Nat.mod_self])
    rw [dite_eq_right h, e1, e2, pow_one]

/-- Formula (6): the product `wordKernel` gives the transition probabilities of the word process in `J` steps. -/
theorem wordStep_pow (a b : ℝ) (J : ℕ) (u w : Fin m → Bool) : (wordStep a b ^ J) u w = wordKernel a b J u w := by
  induction J generalizing w with
  | zero => rw [pow_zero, Matrix.one_apply, wordKernel_zero]
  | succ J ih =>
    rw [pow_succ, Matrix.mul_apply, ← wordKernel_add]
    exact Finset.sum_congr rfl fun W _ => by rw [ih, wordStep_eq]

theorem wordDistance_eq {a b : ℝ} (h : a + b - 1 ≠ 1) (J : ℕ) (u : Fin m → Bool) :
    wordDistance a b J u = wordDist a b J u := by
  unfold wordDistance wordDist
  simp only [wordStep_pow]
  exact half_sum_abs (by rw [wordKernel_sum, wordLaw_sum h])

/-! ## Hoeffding's inequality for the letters -/

/-- Hoeffding's lemma for a random bit. -/
theorem bit_exp_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : ℝ) :
    p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (0 - p)) ≤ Real.exp (s ^ 2 / 8) := by
  let μ : Measure ℝ := ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0
  have h1' : 0 ≤ 1 - p := by linarith
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h0 h1', add_sub_cancel, ENNReal.ofReal_one]⟩
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = p * f 1 + (1 - p) * f 0 := by
    intro f
    have hi : ∀ (c : ℝ) (y : ℝ), Integrable f (ENNReal.ofReal c • Measure.dirac y) := fun c y =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1', smul_eq_mul, smul_eq_mul]
  have hb : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure ((ae_dirac_iff (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc).2 (by norm_num)) _
    · exact Measure.ae_smul_measure ((ae_dirac_iff (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc).2 (by norm_num)) _
  have key := (hasSubgaussianMGF_of_mem_Icc (X := fun x : ℝ => x) aemeasurable_id hb).mgf_le s
  have hmean : ∫ x, x ∂μ = p := by rw [hint fun x => x]; ring
  rw [hmean] at key
  unfold mgf at key
  rw [hint fun x => Real.exp (s * (x - p))] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  push_cast
  rw [sub_zero, norm_one]
  norm_num
  ring

/-- One factor of the exponential moment of the sum of the centred letters. -/
theorem centredLetter_exp {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h : a + b - 1 ≠ 1) (s : ℝ) (i : Fin m) :
    ∑ w, letterLaw a b w * Real.exp (s * centredLetter a b i w) ≤ Real.exp (s ^ 2 / 8) := by
  have h3 := letterLaw_sum h
  have h1 := letterLaw_nonneg ha1 hb1 true
  have h2 := letterLaw_nonneg ha1 hb1 false
  have e : letterLaw a b false = 1 - letterLaw a b true := by linarith
  rw [Fintype.sum_bool]
  unfold centredLetter
  by_cases hi : i.val = 0
  · simp only [ite_eq_left hi, mul_zero, Real.exp_zero, mul_one, h3]
    exact Real.one_le_exp (by positivity)
  · simp only [ite_eq_right hi, ite_true, Bool.false_eq_true, ite_false]
    rw [e]
    exact bit_exp_le h1 (by linarith) s

/-- Hoeffding's inequality for the sum `W_1 + ⋯ + W_(m-1)`, for one side at a time: `c = 1` is the upper one and `c = -1`
the lower one. -/
theorem letterSum_hoeffding {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h : a + b - 1 ≠ 1) (hm : 1 ≤ m) {c r : ℝ}
    (hc : c ^ 2 = 1) (hr : 0 ≤ r) (B : (Fin m → Bool) → Prop) [DecidablePred B]
    (hB : ∀ W, B W → r ≤ c * ((tailSum W : ℝ) - (m - 1) * letterLaw a b true)) :
    ∑ W, (if B W then wordLaw a b W else 0) ≤ Real.exp (-(2 * r ^ 2 / m)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set l : ℝ := 4 * r / m with hl
  have hl0 : 0 ≤ l := by positivity
  have h1 : ∀ W : Fin m → Bool, (if B W then wordLaw a b W else 0) ≤
      Real.exp (-(l * r)) * ∏ i, (letterLaw a b (W i) * Real.exp (l * c * centredLetter a b i (W i))) := by
    intro W
    have hp := wordLaw_nonneg ha1 hb1 W
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, sum_centredLetter hm]
    change _ ≤ Real.exp (-(l * r)) * (wordLaw a b W * _)
    rw [mul_left_comm, ← Real.exp_add]
    split_ifs with hW
    · refine le_mul_of_one_le_right hp (Real.one_le_exp ?_)
      have := mul_le_mul_of_nonneg_left (hB W hW) hl0
      linarith
    · positivity
  refine (Finset.sum_le_sum fun W _ => h1 W).trans ?_
  rw [← Finset.mul_sum, sum_words fun i w => letterLaw a b w * Real.exp (l * c * centredLetter a b i w)]
  have h2 : ∏ i : Fin m, ∑ w, letterLaw a b w * Real.exp (l * c * centredLetter a b i w) ≤
      ∏ _i : Fin m, Real.exp ((l * c) ^ 2 / 8) :=
    Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (letterLaw_nonneg ha1 hb1 w) (Real.exp_pos _).le) fun i _ => centredLetter_exp ha1 hb1 h _ i
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_add, mul_pow, hc, hl]
  congr 1
  field_simp
  ring

/-! ## The errors in Corollary 4 -/

/-- For a given word at most two of the values `0, 1, 2` of `ρ` have the parity that belongs to the class. -/
theorem sum_class_le {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hm : 1 ≤ m) (e : ℕ) (B : (Fin m → Bool) → Prop)
    [DecidablePred B] : ∑ y : State (m + 1), (if clock y % 2 = e ∧ B (word y) then eqLaw a b y else 0) ≤
      2 * ∑ W, (if B W then wordLaw a b W else 0) := by
  have h0 : ∀ W : Fin m → Bool, 0 ≤ (if B W then wordLaw a b W else 0) := fun W => by
    split_ifs
    · exact wordLaw_nonneg ha1 hb1 W
    · exact le_rfl
  have hinj : Set.InjOn (fun y : State (m + 1) => (word y, rho y / 2))
      ((Finset.univ.filter fun y : State (m + 1) => clock y % 2 = e : Finset (State (m + 1))) : Set (State (m + 1))) := by
    intro y hy z hz hyz
    have h1 : word y = word z := congrArg Prod.fst hyz
    have h2 : rho y / 2 = rho z / 2 := congrArg Prod.snd hyz
    have h3 : clock y % 2 = e := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have h4 : clock z % 2 = e := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
    refine eq_of_word_clock hm h1 ?_
    rw [clock_eq, h1] at h3 ⊢
    rw [clock_eq] at h4 ⊢
    omega
  calc _ = ∑ y ∈ Finset.univ.filter (fun y : State (m + 1) => clock y % 2 = e),
          (if B (word y) then wordLaw a b (word y) else 0) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun y _ => ite_and _ _ _ _
    _ = ∑ q ∈ (Finset.univ.filter fun y : State (m + 1) => clock y % 2 = e).image (fun y => (word y, rho y / 2)),
          (if B q.1 then wordLaw a b q.1 else 0) := by rw [Finset.sum_image hinj]
    _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin m → Bool)) ×ˢ Finset.range 2, (if B q.1 then wordLaw a b q.1 else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => h0 q.1
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hq
        have := rho_le_two hm y
        exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by simp only; omega)⟩
    _ = _ := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
        norm_num

theorem earlyWeight_eq (a b : ℝ) (J : ℕ) (x : State (m + 1)) (t : ℕ) : earlyWeight a b J x t =
    ∑ y : State (m + 1), (if clock y % 2 = (clock x + t) % 2 ∧ t + clock y < 2 * J + clock x then eqLaw a b y else 0) := by
  unfold earlyWeight classWeight
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : t + clock y < 2 * J + clock x <;> by_cases h2 : clock y % 2 = (clock x + t) % 2 <;> simp [h1, h2]

theorem letterLaw_true_le {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h : a + b - 1 ≠ 1) : letterLaw a b true ≤ 1 := by
  linarith [letterLaw_sum h, letterLaw_nonneg ha1 hb1 false]

theorem earlyWeight_le {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hne : a + b - 1 ≠ 1) (hm : 1 ≤ m) (x : State (m + 1))
    (t J : ℕ) {h : ℝ} (hh : 1 ≤ h) (hJ : (J : ℝ) ≤ ((t : ℝ) - clock x + letterLaw a b true * m) / 2 - h) :
    earlyWeight a b J x t ≤ 2 * Real.exp (-(2 * h ^ 2 / m)) := by
  classical
  have hp1 := letterLaw_true_le ha1 hb1 hne
  let B : (Fin m → Bool) → Prop := fun W => (tailSum W : ℝ) ≤ letterLaw a b true * m - 2 * h
  rw [earlyWeight_eq]
  calc _ ≤ ∑ y : State (m + 1), (if clock y % 2 = (clock x + t) % 2 ∧ B (word y) then eqLaw a b y else 0) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h0 := eqLaw_nonneg ha1 hb1 y
        by_cases h1 : clock y % 2 = (clock x + t) % 2 ∧ t + clock y < 2 * J + clock x
        · have h2 : B (word y) := by
            change (tailSum (word y) : ℝ) ≤ letterLaw a b true * m - 2 * h
            have h3 : (tailSum (word y) : ℝ) ≤ clock y := by rw [clock_eq]; exact_mod_cast Nat.le_add_left _ _
            have h4 : (t : ℝ) + clock y < 2 * J + clock x := by exact_mod_cast h1.2
            linarith
          rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h2⟩]
        · rw [ite_eq_right h1]
          split_ifs
          · exact h0
          · exact le_rfl
    _ ≤ 2 * ∑ W, (if B W then wordLaw a b W else 0) := sum_class_le ha1 hb1 hm _ B
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (letterSum_hoeffding (c := -1) ha1 hb1 hne hm (by norm_num) (by linarith) B
          fun W hW => ?_) (by norm_num)
        have hW' : (tailSum W : ℝ) ≤ letterLaw a b true * m - 2 * h := hW
        linarith

theorem lateWeight_le {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hne : a + b - 1 ≠ 1) (hm : 1 ≤ m) (x : State (m + 1))
    (t J : ℕ) {h : ℝ} (hh : 1 ≤ h) (hJ : ((t : ℝ) - clock x + letterLaw a b true * m) / 2 + h ≤ J) :
    lateWeight a b J x t ≤ Real.exp (-(2 * h ^ 2 / m)) := by
  have hp0 := letterLaw_nonneg ha1 hb1 true
  refine letterSum_hoeffding (c := 1) ha1 hb1 hne hm (by norm_num) (by linarith)
    (fun W => 2 * J + clock x < t + tailSum W) fun W hW => ?_
  have hW' : 2 * (J : ℝ) + clock x < t + tailSum W := by exact_mod_cast hW
  linarith

end CutoffRuleCellularAutomatonDriven
