/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Rates with `a + b = 1`

Let `n = m + 1 ≥ 2` and `a, b ∈ [0, 1]` with `a + b = 1`. From time `3 m - 1 = 3 n - 4` on the law of the row is exactly
the equilibrium on the class occupied at that time. If `0 < a < 1`, this fails one step earlier, the nonzero eigenvalues of
`P` are `1` and `-1`, both simple, and the longest Jordan chain at `0` has length `3 n - 4`.
-/

@[expose] public section

open Polynomial

namespace CutoffRuleCellularAutomatonDriven

variable {m : ℕ} {a b : ℝ}

theorem letterKernel_balanced (hab : a + b = 1) {r : ℕ} (hr : 1 ≤ r) (u w : Bool) :
    (letterKernel a b ^ r) u w = letterLaw a b w := by
  have h : a + b - 1 = 0 := by linarith
  rw [letterKernel_pow (by rw [h]; exact zero_ne_one), h, zero_pow (by omega), zero_mul, add_zero]

/-- After `3 m - 1` steps all letters have been refreshed. -/
theorem kernel_pow_balanced (hm : 1 ≤ m) (hab : a + b = 1) {t : ℕ} (ht : 3 * m - 1 ≤ t) (x y : State (m + 1)) :
    (rateKernel a b (baseOrder m) ^ t) x y = classWeight a b (clock x + t) y := by
  unfold classWeight
  split_ifs with h
  · have hx := clock_le hm x
    rw [(kernel_pow hm a b t x y).1 ((t + clock y - clock x) / 2) (by omega)]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine letterKernel_balanced hab ?_ _ _
    rw [Nat.one_le_div_iff (by omega)]
    omega
  · exact (kernel_pow hm a b t x y).2 fun J hJ => h (by omega)

theorem abs_kappa_balanced (hab : a + b = 1) : |a + b - 1| < 1 := by
  rw [hab, sub_self, abs_zero]; exact one_pos

theorem baseDist_balanced (hm : 1 ≤ m) (hab : a + b = 1) {t : ℕ} (ht : 3 * m - 1 ≤ t) : baseDist m a b t = 0 := by
  refine le_antisymm (baseDist_le fun x => ?_) ?_
  · rw [startDist_base]
    simp [kernel_pow_balanced hm hab ht]
  · exact (startDist_nonneg a b _ _ (fun _ => false) t).trans (startDist_le_baseDist a b _ t)

theorem eqLaw_pos (hab : a + b = 1) (h0 : 0 < a) (h1 : a < 1) (y : State (m + 1)) : 0 < eqLaw a b y := by
  refine Finset.prod_pos fun i _ => ?_
  have hκ : 1 - (a + b - 1) = 1 := by linarith
  cases word y i <;> simp only [letterLaw, ite_true, Bool.false_eq_true, ite_false, hκ, div_one] <;> linarith

/-- The pair of states for which time `3 m - 2` is too short. -/
theorem exists_late_pair (hm : 1 ≤ m) (a b : ℝ) : ∃ x y : State (m + 1),
    clock y % 2 = (clock x + (3 * m - 2)) % 2 ∧ (rateKernel a b (baseOrder m) ^ (3 * m - 2)) x y = 0 := by
  obtain ⟨x, hx, hcx⟩ := exists_clock_max hm
  obtain ⟨y, hy, hcy⟩ := exists_clock_zero hm
  refine ⟨x, y, by omega, ?_⟩
  rw [(kernel_pow hm a b _ x y).1 (m - 1) (by omega)]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) ?_
  have e : (m - 1 + 0) / m = 0 := Nat.div_eq_of_lt (by omega)
  rw [hx, hy]
  simp only [e, pow_zero, Matrix.one_apply]
  simp

theorem baseDist_late (hm : 1 ≤ m) (hab : a + b = 1) (h0 : 0 < a) (h1 : a < 1) : 0 < baseDist m a b (3 * m - 2) := by
  obtain ⟨x, y, hc, hP⟩ := exists_late_pair hm a b
  refine lt_of_lt_of_le ?_ (startDist_le_baseDist a b x _)
  rw [startDist_base]
  refine mul_pos (by norm_num) (Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨y, Finset.mem_univ _, ?_⟩)
  rw [hP, classWeight, ite_eq_left hc, zero_sub, abs_neg]
  exact abs_pos.2 (eqLaw_pos hab h0 h1 y).ne'

/-! ## Powers of the matrix for an arbitrary order -/

theorem complex_pow_balanced (hm : 1 ≤ m) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hab : a + b = 1)
    {σ : Equiv.Perm (Fin (m + 1))} {h : Equiv.Perm (State (m + 1))} (hh : IsRelabelling σ h) {t : ℕ}
    (ht : 3 * m - 1 ≤ t) (x y : State (m + 1)) :
    (complexKernel a b σ ^ t) x y = ((classWeight a b (clock (h x) + t) (h y) : ℝ) : ℂ) := by
  rw [complexKernel_pow, rateKernel_pow_relabel hh ha ha1 hb hb1, kernel_pow_balanced hm hab ht]

theorem complex_pow_add_two (hm : 1 ≤ m) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hab : a + b = 1)
    (σ : Equiv.Perm (Fin (m + 1))) {t : ℕ} (ht : 3 * m - 1 ≤ t) :
    complexKernel a b σ ^ (t + 2) = complexKernel a b σ ^ t := by
  obtain ⟨h, hh⟩ := exists_relabelling σ
  ext x y
  rw [complex_pow_balanced hm ha ha1 hb hb1 hab hh ht, complex_pow_balanced hm ha ha1 hb hb1 hab hh (by omega),
    classWeight_congr (s' := clock (h x) + t) (by omega)]

theorem eigenvalue_balanced (hm : 1 ≤ m) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hab : a + b = 1)
    (σ : Equiv.Perm (Fin (m + 1))) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (complexKernel a b σ)) (h0 : μ ≠ 0) :
    μ = 1 ∨ μ = -1 := by
  have h1 := spectrum.subset_polynomial_aeval (complexKernel a b σ) (X ^ (3 * m - 1 + 2) - X ^ (3 * m - 1) : ℂ[X])
    ⟨μ, hμ, rfl⟩
  rw [map_sub, map_pow, map_pow, aeval_X, complex_pow_add_two hm ha ha1 hb hb1 hab σ le_rfl, sub_self,
    spectrum.zero_eq, Set.mem_singleton_iff] at h1
  simp only [eval_sub, eval_pow, eval_X] at h1
  have h2 : μ ^ (3 * m - 1) * (μ ^ 2 - 1) = 0 := by rw [← h1]; ring
  have h3 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ h0)
  have h4 : (μ - 1) * (μ + 1) = 0 := by rw [← h3]; ring
  exact (mul_eq_zero.1 h4).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left

/-! ## The eigenvalues `1` and `-1` are simple -/

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `A ^ (N + 2) = A ^ N`, then a generalized eigenvector for `s = ±1` is an eigenvector. -/
theorem mulVec_eq_of_generalized (A : Matrix ι ι ℂ) (N : ℕ) (hA : A ^ (N + 2) = A ^ N) {s : ℂ} (hs : s ^ 2 = 1)
    (v : ι → ℂ) (k : ℕ) (hv : Matrix.mulVec ((A - s • (1 : Matrix ι ι ℂ)) ^ k) v = 0) : Matrix.mulVec A v = s • v := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hs2 : s + s ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hs0
  let p : ℂ[X] := X - C s
  have c1 : IsCoprime p X := by
    have := isCoprime_X_sub_C_of_isUnit_sub (R := ℂ) (a := s) (b := 0) (by rw [sub_zero]; exact isUnit_iff_ne_zero.2 hs0)
    rwa [C_0, sub_zero] at this
  have c2 : IsCoprime p (X + C s) := by
    have := isCoprime_X_sub_C_of_isUnit_sub (R := ℂ) (a := s) (b := -s)
      (by rw [sub_neg_eq_add]; exact isUnit_iff_ne_zero.2 hs2)
    rwa [C_neg, sub_neg_eq_add] at this
  obtain ⟨f, g, hfg⟩ : IsCoprime (p ^ k) (X ^ N * (X + C s)) :=
    IsCoprime.mul_right (IsCoprime.pow c1) (IsCoprime.pow_left c2)
  have e1 : p = f * p ^ k * p + g * (X ^ N * (X + C s)) * p := by rw [← add_mul, hfg, one_mul]
  have e2 : X ^ N * (X + C s) * p = X ^ (N + 2) - X ^ N := by
    have : (C s : ℂ[X]) * C s = 1 := by rw [← C_mul, ← sq, hs, C_1]
    change X ^ N * (X + C s) * (X - C s) = _
    linear_combination (-X ^ N) * this
  have hp : aeval A p = A - s • (1 : Matrix ι ι ℂ) := by
    change aeval A (X - C s) = _
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have e3 : aeval A p = aeval A (p * f) * (A - s • (1 : Matrix ι ι ℂ)) ^ k := by
    conv_lhs => rw [e1]
    rw [mul_assoc g, e2, map_add, map_mul (aeval A) g, map_sub, map_pow, map_pow, aeval_X, hA, sub_self, mul_zero,
      add_zero, show f * p ^ k * p = p * f * p ^ k by ring, map_mul, map_pow (aeval A) p, hp]
  have h2 : Matrix.mulVec (A - s • (1 : Matrix ι ι ℂ)) v = 0 := by
    rw [← hp, e3, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h2
  exact h2

/-- The multiplicity of `s` is `1` if the generalized eigenvectors are the multiples of one eigenvector. -/
theorem rootMultiplicity_eq_one (A : Matrix ι ι ℂ) (s : ℂ) (e : ι → ℂ) (he : e ≠ 0) (hAe : Matrix.mulVec A e = s • e)
    (h : ∀ (v : ι → ℂ) (k : ℕ), Matrix.mulVec ((A - s • (1 : Matrix ι ι ℂ)) ^ k) v = 0 → ∃ c : ℂ, v = c • e) :
    A.charpoly.rootMultiplicity s = 1 := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq]
  have key : ∀ (v : ι → ℂ) (k : ℕ), ((Matrix.toLin' A - s • (1 : Module.End ℂ (ι → ℂ))) ^ k) v =
      Matrix.mulVec ((A - s • (1 : Matrix ι ι ℂ)) ^ k) v := by
    intro v k
    have h1 : Matrix.toLin' A - s • (1 : Module.End ℂ (ι → ℂ)) =
        (Matrix.toLinAlgEquiv' (R := ℂ) (n := ι)) (A - s • (1 : Matrix ι ι ℂ)) := by
      rw [map_sub, map_smul, map_one]; rfl
    rw [h1, ← map_pow]
    rfl
  have hmem : ∀ v : ι → ℂ, v ∈ Module.End.maxGenEigenspace (Matrix.toLin' A) s ↔
      ∃ k : ℕ, Matrix.mulVec ((A - s • (1 : Matrix ι ι ℂ)) ^ k) v = 0 := by
    intro v
    rw [Module.End.mem_maxGenEigenspace]
    simp only [key]
  have he' : e ∈ Module.End.maxGenEigenspace (Matrix.toLin' A) s := by
    refine (hmem e).2 ⟨1, ?_⟩
    rw [pow_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAe, sub_self]
  rw [finrank_eq_one_iff_of_nonzero' (⟨e, he'⟩ : Module.End.maxGenEigenspace (Matrix.toLin' A) s)
    fun hc => he (congrArg Subtype.val hc)]
  rintro ⟨w, hw⟩
  obtain ⟨k, hk⟩ := (hmem w).1 hw
  obtain ⟨c, hc⟩ := h w k hk
  exact ⟨c, Subtype.ext hc.symm⟩

end

/-- The eigenvector for `s = ±1`: its value is `1` on the states with even clock and `s` on the others. -/
noncomputable def signVector (m : ℕ) (s : ℂ) (x : State (m + 1)) : ℂ := s ^ clock x

theorem pow_parity {s : ℂ} (hs : s ^ 2 = 1) {i j : ℕ} (h : i % 2 = j % 2) : s ^ i = s ^ j := by
  rw [← Nat.div_add_mod i 2, ← Nat.div_add_mod j 2, pow_add, pow_add, pow_mul, pow_mul, hs, one_pow, one_pow, h]

theorem signVector_eigen (hm : 1 ≤ m) (a b : ℝ) {s : ℂ} (hs : s ^ 2 = 1) :
    Matrix.mulVec (complexKernel a b (baseOrder m)) (signVector m s) = s • signVector m s := by
  funext x
  change ∑ y, ((rateKernel a b (baseOrder m) x y : ℝ) : ℂ) * s ^ clock y = s * s ^ clock x
  have h : ∀ y, ((rateKernel a b (baseOrder m) x y : ℝ) : ℂ) * s ^ clock y =
      ((rateKernel a b (baseOrder m) x y : ℝ) : ℂ) * s ^ (clock x + 1) := by
    intro y
    by_cases h0 : rateKernel a b (baseOrder m) x y = 0
    · rw [h0]; simp
    · rw [pow_parity hs (kernel_pow_parity hm (t := 1) (by rwa [pow_one]))]
  simp only [h]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, rateKernel_sum, Complex.ofReal_one, one_mul, pow_succ, mul_comm]

theorem simple_root (hm : 1 ≤ m) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hab : a + b = 1) {s : ℂ}
    (hs : s ^ 2 = 1) (σ : Equiv.Perm (Fin (m + 1))) : (complexKernel a b σ).charpoly.rootMultiplicity s = 1 := by
  obtain ⟨h, hh⟩ := exists_relabelling σ
  rw [complexKernel_reindex ha ha1 hb hb1 hh]
  change (Matrix.reindex h.symm h.symm (complexKernel a b (baseOrder m))).charpoly.rootMultiplicity s = 1
  rw [Matrix.charpoly_reindex]
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  set A := complexKernel a b (baseOrder m) with hA
  refine rootMultiplicity_eq_one A s (signVector m s) (fun hc => ?_) (signVector_eigen hm a b hs) fun v k hv => ?_
  · exact pow_ne_zero _ hs0 (congrFun hc (fun _ => false))
  · have h1 := mulVec_eq_of_generalized A (3 * m - 1) (complex_pow_add_two hm ha ha1 hb hb1 hab _ le_rfl) hs v k hv
    have h2 : ∀ t, Matrix.mulVec (A ^ t) v = s ^ t • v := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h1, smul_smul, pow_succ]
    obtain ⟨x₀, -, hx₀⟩ := exists_clock_zero (m := m) hm
    refine ⟨v x₀, funext fun x => ?_⟩
    -- the equilibrium mean of `v` over the class of `clock x` is equal to `v x` and also to `s ^ clock x * v x₀`
    have h3 : ∀ x t, 3 * m - 1 ≤ t → s ^ t * v x = ∑ y, ((classWeight a b (clock x + t) y : ℝ) : ℂ) * v y := by
      intro x t ht
      have := congrFun (h2 t) x
      rw [Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      change ∑ y, (A ^ t) x y * v y = _
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hA, complexKernel_pow, kernel_pow_balanced hm hab ht]
    have h4 := h3 x (4 * m) (by omega)
    have h5 := h3 x₀ (4 * m + clock x) (by omega)
    rw [classWeight_congr (s' := clock x + 4 * m) (by rw [hx₀]; omega), ← h4,
      pow_parity hs (show 4 * m % 2 = 0 % 2 by omega), pow_parity hs (show (4 * m + clock x) % 2 = clock x % 2 by omega),
      pow_zero, one_mul] at h5
    rw [← h5, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl

/-! ## The Jordan block at `0` -/

theorem hasJordanChain_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (k : ℕ) :
    HasJordanChain A 0 k ↔ ∃ v : ι → ℂ, Matrix.mulVec (A ^ k) v = 0 ∧ Matrix.mulVec (A ^ (k - 1)) v ≠ 0 := by
  unfold HasJordanChain
  rw [zero_smul, sub_zero]

theorem largest_block (hm : 1 ≤ m) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hab : a + b = 1) (h0 : 0 < a)
    (h1 : a < 1) (σ : Equiv.Perm (Fin (m + 1))) : LargestJordanBlock (complexKernel a b σ) 0 (3 * m - 1) := by
  have hper := fun {t : ℕ} (ht : 3 * m - 1 ≤ t) => complex_pow_add_two hm ha ha1 hb hb1 hab σ ht
  set A := complexKernel a b σ with hA
  constructor
  · rw [Set.mem_ofPred_eq, hasJordanChain_zero]
    obtain ⟨h, hh⟩ := exists_relabelling σ
    obtain ⟨x, y, hc, hP⟩ := exists_late_pair hm a b
    have e : ∀ t, Matrix.mulVec (A ^ t) (fun z => (A ^ 2) z (h.symm y) -
        (1 : Matrix (State (m + 1)) (State (m + 1)) ℂ) z (h.symm y)) =
        fun z => (A ^ (t + 2)) z (h.symm y) - (A ^ t) z (h.symm y) := by
      intro t
      funext z
      rw [pow_add]
      nth_rewrite 3 [← mul_one (A ^ t)]
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by rw [mul_sub]
    refine ⟨fun z => (A ^ 2) z (h.symm y) - (1 : Matrix (State (m + 1)) (State (m + 1)) ℂ) z (h.symm y), ?_, ?_⟩
    · rw [e, hper le_rfl]
      funext z
      simp
    · intro hzero
      have e1 : (A ^ (3 * m - 1 - 1 + 2)) (h.symm x) (h.symm y) - (A ^ (3 * m - 1 - 1)) (h.symm x) (h.symm y) = 0 :=
        congrFun ((e _).symm.trans hzero) (h.symm x)
      rw [hA, complex_pow_balanced hm ha ha1 hb hb1 hab hh (by omega), complexKernel_pow,
        rateKernel_pow_relabel hh ha ha1 hb hb1, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        show 3 * m - 1 - 1 = 3 * m - 2 by omega, hP, Complex.ofReal_zero, sub_zero, Complex.ofReal_eq_zero, classWeight,
        ite_eq_left (by omega)] at e1
      exact (eqLaw_pos hab h0 h1 y).ne' e1
  · rintro k hk
    rw [Set.mem_ofPred_eq, hasJordanChain_zero] at hk
    obtain ⟨v, hv, hv'⟩ := hk
    by_contra hcon
    push Not at hcon
    refine hv' ?_
    have e : ∀ j, A ^ (k - 1 + 2 * j) = A ^ (k - 1) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [show k - 1 + 2 * (j + 1) = k - 1 + 2 * j + 2 by ring, hper (by omega), ih]
    rw [← e 1, show k - 1 + 2 * 1 = 1 + k by omega, pow_add, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

end CutoffRuleCellularAutomatonDriven
