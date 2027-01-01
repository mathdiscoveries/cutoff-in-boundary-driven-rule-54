/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.ProductLaw

/-!
# The sum of squares and the uniform approximation

Let `a, b ∈ [0, 1)` with `a + b - 1 ≠ 0`. This file bounds the sum `biasSum J = Σ β_i ^ 2` of the squares of the numbers
`β_i = κ ^ ⌊(J + i) / m⌋ φ(u_((J + i) mod m))`, compares it for nearby `J`, and shows that the distance `D_x(J)` of the
word process from the product law is close to `normalDist (biasSum J)` for long words, uniformly in the start and in `J`.
-/

@[expose] public section

open Filter Topology

namespace CutoffRuleCellularAutomatonDriven

variable {m : ℕ}

/-- The number `β_i = κ ^ ⌊(J + i) / m⌋ φ(u_((J + i) mod m))`. -/
noncomputable def wordBias (a b : ℝ) (J : ℕ) (u : Fin m → Bool) (i : Fin m) : ℝ :=
  (a + b - 1) ^ ((J + i.val) / m) * letterSign a b (u (cyclicIndex J i))

/-- The sum `S_x(J) = Σ β_i ^ 2`. -/
noncomputable def biasSum (a b : ℝ) (J : ℕ) (u : Fin m → Bool) : ℝ := ∑ i, wordBias a b J u i ^ 2

/-- The larger one of the numbers `φ(0) ^ 2` and `φ(1) ^ 2`. -/
noncomputable def signMax (a b : ℝ) : ℝ := max (letterSign a b true ^ 2) (letterSign a b false ^ 2)

/-- The smaller one of the numbers `φ(0) ^ 2` and `φ(1) ^ 2`. -/
noncomputable def signMin (a b : ℝ) : ℝ := min (letterSign a b true ^ 2) (letterSign a b false ^ 2)

/-- The constant `C_0` of Lemma 6. -/
noncomputable def stepConst (a b : ℝ) : ℝ := signMax a b / (signMin a b * (a + b - 1) ^ 2)

theorem sign_sq_le (a b : ℝ) (w : Bool) : letterSign a b w ^ 2 ≤ signMax a b := by
  cases w
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem le_sign_sq (a b : ℝ) (w : Bool) : signMin a b ≤ letterSign a b w ^ 2 := by
  cases w
  · exact min_le_right _ _
  · exact min_le_left _ _

section

variable {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (hκ : a + b - 1 ≠ 0)

include ha1 hb1 in
theorem signMin_pos : 0 < signMin a b :=
  lt_min (sq_pos_of_ne_zero (letterSign_ne_zero ha1 hb1 _)) (sq_pos_of_ne_zero (letterSign_ne_zero ha1 hb1 _))

include ha1 hb1 in
theorem signMax_pos : 0 < signMax a b :=
  (signMin_pos ha1 hb1).trans_le ((le_sign_sq a b true).trans (sign_sq_le a b true))

include ha1 hb1 in
/-- The bound `M ≥ 1` for `M = max |φ|`, as `M ^ 2 = signMax a b`. -/
theorem one_le_signMax : 1 ≤ signMax a b := by
  have h1 := letterSign_second ha1 hb1
  have h2 := letterLaw_sum (kappa_ne_one' ha1 hb1)
  rw [Fintype.sum_bool] at h1
  have h3 := mul_le_mul_of_nonneg_left (sign_sq_le a b true) (letterLaw_pos ha1 hb1 true).le
  have h4 := mul_le_mul_of_nonneg_left (sign_sq_le a b false) (letterLaw_pos ha1 hb1 false).le
  calc (1 : ℝ) ≤ (letterLaw a b true + letterLaw a b false) * signMax a b := by linarith
    _ = signMax a b := by rw [h2, one_mul]

include ha1 hb1 hκ in
theorem stepConst_pos : 0 < stepConst a b :=
  div_pos (signMax_pos ha1 hb1) (mul_pos (signMin_pos ha1 hb1) (sq_pos_of_ne_zero hκ))

/-- The transition probabilities of the word process as a product density. -/
theorem wordKernel_density (ha1 : a < 1) (hb1 : b < 1) (J : ℕ) (u W : Fin m → Bool) :
    wordKernel a b J u W = ∏ i, (letterLaw a b (W i) * (1 + wordBias a b J u i * letterSign a b (W i))) := by
  unfold wordKernel wordBias
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [letterKernel_pow (kappa_ne_one' ha1 hb1), delta_eq ha1 hb1]
  ring

theorem wordDist_eq (ha1 : a < 1) (hb1 : b < 1) (J : ℕ) (u : Fin m → Bool) :
    wordDist a b J u = densityDist (letterLaw a b) (letterSign a b) (wordBias a b J u) := by
  unfold wordDist densityDist
  simp only [wordKernel_density ha1 hb1]
  rfl

/-- The density is nonnegative, as its product with the positive weight is an entry of a stochastic matrix. -/
theorem one_add_bias_nonneg (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (J : ℕ) (u : Fin m → Bool)
    (i : Fin m) (w : Bool) : 0 ≤ 1 + wordBias a b J u i * letterSign a b w := by
  have h1 := letterKernel_pow_nonneg ha ha1.le hb hb1.le ((J + i.val) / m) (u (cyclicIndex J i)) w
  rw [letterKernel_pow (kappa_ne_one' ha1 hb1), delta_eq ha1 hb1] at h1
  refine nonneg_of_mul_nonneg_right (a := letterLaw a b w) ?_ (letterLaw_pos ha1 hb1 w)
  refine h1.trans_eq ?_
  unfold wordBias
  ring

/-! ## The sum of squares -/

/-- The terms of `biasSum`, with indices in `ℕ`. -/
noncomputable def biasTerm (a b : ℝ) (hm : 1 ≤ m) (u : Fin m → Bool) (k : ℕ) : ℝ :=
  ((a + b - 1) ^ (k / m) * letterSign a b (u ⟨k % m, Nat.mod_lt _ hm⟩)) ^ 2

theorem biasSum_eq (a b : ℝ) (hm : 1 ≤ m) (u : Fin m → Bool) (J : ℕ) :
    biasSum a b J u = ∑ i ∈ Finset.range m, biasTerm a b hm u (J + i) :=
  (Fin.sum_univ_eq_sum_range (fun i => biasTerm a b hm u (J + i)) m).symm ▸ rfl

theorem biasTerm_period (a b : ℝ) (hm : 1 ≤ m) (u : Fin m → Bool) (k : ℕ) :
    biasTerm a b hm u (k + m) = (a + b - 1) ^ 2 * biasTerm a b hm u k := by
  unfold biasTerm
  have e1 : (k + m) / m = k / m + 1 := Nat.add_div_right _ hm
  have e2 : (⟨(k + m) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨k % m, Nat.mod_lt _ hm⟩ := Fin.ext (Nat.add_mod_right _ _)
  rw [e1, e2, pow_succ]
  ring

theorem biasSum_succ (a b : ℝ) (hm : 1 ≤ m) (u : Fin m → Bool) (J : ℕ) :
    biasSum a b (J + 1) u = biasSum a b J u - (1 - (a + b - 1) ^ 2) * biasTerm a b hm u J := by
  rw [biasSum_eq a b hm, biasSum_eq a b hm]
  have h1 := Finset.sum_range_succ (fun i => biasTerm a b hm u (J + i)) m
  have h2 := Finset.sum_range_succ' (fun i => biasTerm a b hm u (J + i)) m
  have h3 : ∑ i ∈ Finset.range m, biasTerm a b hm u (J + 1 + i) =
      ∑ i ∈ Finset.range m, biasTerm a b hm u (J + (i + 1)) :=
    Finset.sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1 i]
  rw [biasTerm_period] at h1
  rw [add_zero] at h2
  rw [h3]
  linarith

theorem biasSum_nonneg (a b : ℝ) (J : ℕ) (u : Fin m → Bool) : 0 ≤ biasSum a b J u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

include ha ha1 hb hb1 in
theorem kappa_sq_le : (a + b - 1) ^ 2 ≤ 1 := by
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> linarith

include ha ha1 hb hb1 in
theorem biasSum_antitone (hm : 1 ≤ m) (u : Fin m → Bool) : Antitone fun J => biasSum a b J u :=
  antitone_nat_of_succ_le fun J => by
    rw [biasSum_succ a b hm]
    have h1 := kappa_sq_le ha ha1 hb hb1
    have h2 : 0 ≤ biasTerm a b hm u J := sq_nonneg _
    nlinarith

theorem pow_sq_comm (κ : ℝ) (r : ℕ) : (κ ^ r) ^ 2 = (κ ^ 2) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]

theorem wordBias_sq_le (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (J : ℕ) (u : Fin m → Bool)
    (i : Fin m) : wordBias a b J u i ^ 2 ≤ signMax a b * ((a + b - 1) ^ 2) ^ (J / m) := by
  unfold wordBias
  rw [mul_pow, pow_sq_comm, mul_comm]
  refine mul_le_mul (sign_sq_le _ _ _) ?_ (by positivity) (signMax_pos ha1 hb1).le
  exact pow_le_pow_of_le_one (sq_nonneg _) (kappa_sq_le ha ha1 hb hb1) (Nat.div_le_div_right (Nat.le_add_right _ _))

theorem le_wordBias_sq (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (J : ℕ) (u : Fin m → Bool)
    (i : Fin m) : signMin a b * ((a + b - 1) ^ 2) ^ (J / m + 1) ≤ wordBias a b J u i ^ 2 := by
  unfold wordBias
  rw [mul_pow, pow_sq_comm, mul_comm (((a + b - 1) ^ 2) ^ _)]
  refine mul_le_mul (le_sign_sq _ _ _) ?_ (by positivity) (sq_nonneg _)
  refine pow_le_pow_of_le_one (sq_nonneg _) (kappa_sq_le ha ha1 hb hb1) ?_
  rw [← Nat.add_div_right _ i.pos]
  exact Nat.div_le_div_right (Nat.add_le_add_left i.isLt.le _)

theorem le_biasSum (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (J : ℕ) (u : Fin m → Bool) :
    m * (signMin a b * ((a + b - 1) ^ 2) ^ (J / m + 1)) ≤ biasSum a b J u := by
  have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => le_wordBias_sq a b ha ha1 hb hb1 J u i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

theorem biasSum_le (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (J : ℕ) (u : Fin m → Bool) :
    biasSum a b J u ≤ m * (signMax a b * ((a + b - 1) ^ 2) ^ (J / m)) := by
  have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => wordBias_sq_le a b ha ha1 hb hb1 J u i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

include ha ha1 hb hb1 hκ

/-- Each term is at most the fraction `C_0 / m` of the sum. -/
theorem max_le_biasSum (hm : 1 ≤ m) (J : ℕ) (u : Fin m → Bool) :
    signMax a b * ((a + b - 1) ^ 2) ^ (J / m) ≤ stepConst a b / m * biasSum a b J u := by
  have h1 := le_biasSum a b ha ha1 hb hb1 J u
  have h2 := signMin_pos ha1 hb1
  have h3 : 0 < (a + b - 1) ^ 2 := sq_pos_of_ne_zero hκ
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h4 : 0 ≤ stepConst a b / m := (div_pos (stepConst_pos ha1 hb1 hκ) hm0).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 h4)
  unfold stepConst
  field_simp
  ring

theorem biasTerm_le (hm : 1 ≤ m) (J : ℕ) (u : Fin m → Bool) :
    biasTerm a b hm u J ≤ stepConst a b / m * biasSum a b J u := by
  refine le_trans ?_ (max_le_biasSum ha ha1 hb hb1 hκ hm J u)
  unfold biasTerm
  rw [mul_pow, pow_sq_comm, mul_comm]
  exact mul_le_mul_of_nonneg_right (sign_sq_le _ _ _) (by positivity)

/-- Lemma 6 for `j` steps. -/
theorem biasSum_add (hm : 1 ≤ m) (J j : ℕ) (u : Fin m → Bool) :
    (1 - j * (stepConst a b / m)) * biasSum a b J u ≤ biasSum a b (J + j) u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, biasSum_succ a b hm]
    have h1 := biasTerm_le ha ha1 hb hb1 hκ hm (J + j) u
    have h2 : 0 ≤ biasTerm a b hm u (J + j) := sq_nonneg _
    have h3 : biasSum a b (J + j) u ≤ biasSum a b J u := biasSum_antitone ha ha1 hb hb1 hm u (Nat.le_add_right J j)
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have h4 : 0 ≤ stepConst a b / m := (div_pos (stepConst_pos ha1 hb1 hκ) hm0).le
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    have h6 : (1 - (a + b - 1) ^ 2) * biasTerm a b hm u (J + j) ≤ biasTerm a b hm u (J + j) := by
      nlinarith [sq_nonneg (a + b - 1)]
    push_cast
    linarith

/-- Lemma 6, first claim. -/
theorem biasSum_ratio (hm : 1 ≤ m) (J : ℕ) (u : Fin m → Bool) :
    (1 - stepConst a b / m) * biasSum a b J u ≤ biasSum a b (J + 1) u ∧ biasSum a b (J + 1) u ≤ biasSum a b J u :=
  ⟨by simpa using biasSum_add ha ha1 hb hb1 hκ hm J 1 u, biasSum_antitone ha ha1 hb hb1 hm u (Nat.le_succ J)⟩

/-- Lemma 6, second claim. -/
theorem biasSum_bounds (hm : 1 ≤ m) (J : ℕ) (u : Fin m → Bool) :
    signMin a b * (a + b - 1) ^ 2 * (m * |a + b - 1| ^ (2 * (J : ℝ) / m)) ≤ biasSum a b J u ∧
    biasSum a b J u ≤ signMax a b / (a + b - 1) ^ 2 * (m * |a + b - 1| ^ (2 * (J : ℝ) / m)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h0 : 0 < |a + b - 1| := abs_pos.2 hκ
  have h1 : |a + b - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : 0 < (a + b - 1) ^ 2 := sq_pos_of_ne_zero hκ
  have hconv : ∀ r : ℕ, ((a + b - 1) ^ 2) ^ r = |a + b - 1| ^ (2 * (r : ℝ)) := by
    intro r
    rw [← sq_abs, ← pow_mul, ← Real.rpow_natCast]
    push_cast
    rfl
  have h3 : ((J / m : ℕ) : ℝ) ≤ J / m := Nat.cast_div_le
  have h4 : (J : ℝ) / m < (J / m : ℕ) + 1 := by
    rw [div_lt_iff₀ hm0]
    have := Nat.lt_div_mul_add (a := J) hm
    calc (J : ℝ) < ((J / m * m + m : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by push_cast; ring
  constructor
  · refine le_trans ?_ (le_biasSum a b ha ha1 hb hb1 J u)
    have h5 : |a + b - 1| ^ (2 * (J : ℝ) / m) ≤ ((a + b - 1) ^ 2) ^ (J / m) := by
      rw [hconv]
      refine Real.rpow_le_rpow_of_exponent_ge h0 h1 ?_
      rw [mul_div_assoc]
      linarith
    calc _ ≤ signMin a b * (a + b - 1) ^ 2 * (m * ((a + b - 1) ^ 2) ^ (J / m)) := by
          have := signMin_pos ha1 hb1
          gcongr
      _ = _ := by rw [pow_succ]; ring
  · refine (biasSum_le a b ha ha1 hb hb1 J u).trans ?_
    have h5 : ((a + b - 1) ^ 2) ^ (J / m + 1) ≤ |a + b - 1| ^ (2 * (J : ℝ) / m) := by
      rw [hconv]
      refine Real.rpow_le_rpow_of_exponent_ge h0 h1 ?_
      push_cast
      rw [mul_div_assoc]
      linarith
    calc _ = signMax a b / (a + b - 1) ^ 2 * (m * ((a + b - 1) ^ 2) ^ (J / m + 1)) := by
          field_simp
          ring
      _ ≤ _ := by
          have := signMax_pos ha1 hb1
          gcongr

/-! ## Lemma 5 -/

/-- Lemma 5: the approximation is uniform in the start and in `J`. -/
theorem wordDist_profile {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 1 ≤ m → ∀ (u : Fin m → Bool) (J : ℕ),
    |wordDist a b J u - normalDist (biasSum a b J u)| ≤ ε := by
  have hq : ∀ w, 0 ≤ letterLaw a b w := fun w => (letterLaw_pos ha1 hb1 w).le
  have q1 : ∑ w, letterLaw a b w = 1 := by rw [Fintype.sum_bool]; exact letterLaw_sum (kappa_ne_one' ha1 hb1)
  have hM := signMax_pos ha1 hb1
  have hC := stepConst_pos ha1 hb1 hκ
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (tendsto_normalDist.eventually_const_lt (show 1 - ε < 1 by linarith))
  set s := max s₀ (4 * (1 + signMax a b) / ε) with hs
  have hspos : 0 < s := lt_max_of_lt_right (by positivity)
  obtain ⟨δ, hδ, hsmall⟩ := densityDist_small (letterLaw a b) (letterSign a b) hq q1 (letterSign_mean ha1 hb1)
    (letterSign_second ha1 hb1) s hε
  obtain ⟨N, hN⟩ := exists_nat_ge (stepConst a b * s / δ ^ 2)
  refine ⟨N, fun m hNm hm u J => ?_⟩
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [wordDist_eq ha1 hb1]
  rcases le_total (biasSum a b J u) s with h | h
  · refine hsmall m _ (fun i => ?_) h
    have h1 := (wordBias_sq_le a b ha ha1 hb hb1 J u i).trans (max_le_biasSum ha ha1 hb hb1 hκ hm J u)
    have h2 : stepConst a b / m * biasSum a b J u ≤ δ ^ 2 := by
      have h3 : stepConst a b * s / δ ^ 2 ≤ m := hN.trans (Nat.cast_le.2 hNm)
      rw [div_le_iff₀ (by positivity)] at h3
      rw [div_mul_eq_mul_div, div_le_iff₀ hm0]
      nlinarith [mul_le_mul_of_nonneg_left h hC.le]
    exact abs_le_of_sq_le_sq (h1.trans h2) hδ.le
  · have hpos : 0 < biasSum a b J u := hspos.trans_le h
    have h1 := densityDist_large (letterLaw a b) (letterSign a b) hq q1 (letterSign_mean ha1 hb1)
      (letterSign_second ha1 hb1) (sign_sq_le a b) (wordBias a b J u)
      (one_add_bias_nonneg ha ha1 hb hb1 J u) hpos
    have h2 := densityDist_le_one (letterLaw a b) (letterSign a b) hq q1 (wordBias a b J u)
      (one_add_bias_nonneg ha ha1 hb hb1 J u)
    have h3 : 4 * (1 + signMax a b) / biasSum a b J u ≤ ε := by
      rw [div_le_iff₀ hpos]
      have : 4 * (1 + signMax a b) / ε ≤ biasSum a b J u := (le_max_right _ _).trans h
      rw [div_le_iff₀ hε] at this
      linarith
    have h4 := hs₀ _ ((le_max_left _ _).trans h)
    have h5 := normalDist_le_one (biasSum a b J u)
    change 1 - 4 * (1 + signMax a b) / biasSum a b J u ≤ _ at h1
    rw [abs_le]
    constructor <;> linarith

end

end CutoffRuleCellularAutomatonDriven
