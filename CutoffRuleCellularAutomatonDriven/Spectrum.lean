/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Annihilator
public import CutoffRuleCellularAutomatonDriven.Words

/-!
# The spectrum of a sweep

For a row of `m + 1 ≥ 2` cells, rates `a, b ∈ [0, 1]` with `κ = a + b - 1 ≠ 0` and every update order, the transition
probabilities at the times `s + 2 m k`, for large `s`, are polynomials of degree at most `m` in `κ ^ k`. So the matrix is
annihilated by a polynomial with distinct roots, and `μ ^ (2 m)` is one of the numbers `κ ^ 0, …, κ ^ m` for each
eigenvalue `μ`. If `0 < |κ| < 1`, then `κ` itself occurs among the numbers `μ ^ (2 m)`.
-/

@[expose] public section

open Polynomial

namespace CutoffRuleCellularAutomatonDriven

variable {m : ℕ}

/-- The entries of `K ^ r` are of the form `A + B κ ^ r`, also for `κ = 1`, where `K = 1`. -/
theorem letterKernel_pow_affine {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (u w : Bool) :
    ∃ A B : ℝ, ∀ r : ℕ, (letterKernel a b ^ r) u w = A + B * (a + b - 1) ^ r := by
  by_cases h : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨(1 : Matrix Bool Bool ℝ) u w, 0, fun r => by rw [letterKernel_one_one, one_pow]; ring⟩
  · exact ⟨letterLaw a b w, (if u = w then 1 else 0) - letterLaw a b w, fun r => by
      rw [letterKernel_pow (kappa_ne_one ha1 hb1 h)]; ring⟩

/-- The polynomial `Π (A_i + B_i X)`. -/
noncomputable def affineProd (A B : Fin m → ℂ) : ℂ[X] := ∏ i, (C (A i) + C (B i) * X)

theorem affineProd_natDegree (A B : Fin m → ℂ) : (affineProd A B).natDegree ≤ m := by
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => by
        rw [add_comm]
        exact natDegree_linear_le
    _ = m := by simp

theorem affineProd_eval (A B : Fin m → ℂ) (z : ℂ) : (affineProd A B).eval z = ∏ i, (A i + B i * z) := by
  unfold affineProd
  simp [eval_prod]

/-- The transition probabilities at the times `s + 2 m k`, for `s ≥ m`. -/
theorem entry_polynomial (hm : 1 ≤ m) {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) {s : ℕ} (hs : m ≤ s)
    (x y : State (m + 1)) : ∃ Q : ℂ[X], Q.natDegree ≤ m ∧ ∀ k : ℕ,
      (complexKernel a b (baseOrder m) ^ (s + 2 * m * k)) x y = Q.eval (((a + b - 1 : ℝ) : ℂ) ^ k) := by
  by_cases hJ : ∃ J, s + clock y = 2 * J + clock x
  · obtain ⟨J, hJ⟩ := hJ
    choose A B hAB using fun i : Fin m => letterKernel_pow_affine ha1 hb1 (word x (cyclicIndex J i)) (word y i)
    refine ⟨affineProd (fun i => (A i : ℂ)) fun i => ((B i * (a + b - 1) ^ ((J + i.val) / m) : ℝ) : ℂ),
      affineProd_natDegree _ _, fun k => ?_⟩
    rw [complexKernel_pow, (kernel_pow hm a b _ x y).1 (J + m * k) (by rw [mul_assoc]; omega), affineProd_eval]
    unfold wordKernel
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e1 : (J + m * k + i.val) / m = (J + i.val) / m + k := by
      rw [show J + m * k + i.val = J + i.val + m * k by ring, Nat.add_mul_div_left _ _ hm]
    have e2 : cyclicIndex (J + m * k) i = cyclicIndex J i := Fin.ext (by
      simp only [cyclicIndex]
      rw [show J + m * k + i.val = J + i.val + m * k by ring, Nat.add_mul_mod_self_left])
    rw [e1, e2, hAB, pow_add]
    push_cast
    ring
  · refine ⟨0, by simp, fun k => ?_⟩
    rw [complexKernel_pow, (kernel_pow hm a b _ x y).2, eval_zero, Complex.ofReal_zero]
    intro J hJ'
    have h1 := clock_le hm x
    refine hJ ⟨J - m * k, ?_⟩
    rw [mul_assoc] at hJ'
    omega

/-- The numbers `κ ^ j` with `0 ≤ j ≤ m`. -/
noncomputable def powerSet (m : ℕ) (c : ℂ) : Finset ℂ := (Finset.range (m + 1)).image fun j => c ^ j

theorem mem_powerSet {m : ℕ} {c v : ℂ} : v ∈ powerSet m c ↔ ∃ j ≤ m, c ^ j = v := by
  simp [powerSet]

theorem rootPoly_eval_mem {V : Finset ℂ} {v : ℂ} (hv : v ∈ V) : (rootPoly V 1).eval v = 0 := by
  unfold rootPoly
  rw [eval_prod]
  exact Finset.prod_eq_zero hv (by simp)

theorem rootPoly_eval_ne {V : Finset ℂ} {v : ℂ} (hv : v ∉ V) : (rootPoly V 1).eval v ≠ 0 := by
  unfold rootPoly
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  simp only [pow_one, eval_sub, eval_X, eval_C]
  exact sub_ne_zero.2 fun h => hv (h ▸ hw)

/-- The matrix for `σ` is the matrix for the base order with its rows and columns renamed. -/
theorem complexKernel_reindex {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {σ : Equiv.Perm (Fin (m + 1))} {h : Equiv.Perm (State (m + 1))} (hh : IsRelabelling σ h) :
    complexKernel a b σ = Matrix.reindexAlgEquiv ℂ ℂ h.symm (complexKernel a b (baseOrder m)) := by
  ext x y
  change ((rateKernel a b σ x y : ℝ) : ℂ) = ((rateKernel a b (baseOrder m) (h x) (h y) : ℝ) : ℂ)
  rw [hh a b ha ha1 hb hb1]

section

variable {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hab : a + b ≠ 1)

include ha1 hb1 hab in
theorem base_annihilated (hm : 1 ≤ m) :
    aeval (complexKernel a b (baseOrder m)) (rootPoly (powerSet m ((a + b - 1 : ℝ) : ℂ)) (2 * m)) = 0 := by
  have h1 : complexKernel a b (baseOrder m) ^ m *
      aeval (complexKernel a b (baseOrder m) ^ (2 * m)) (rootPoly (powerSet m ((a + b - 1 : ℝ) : ℂ)) 1) = 0 := by
    ext x y
    obtain ⟨Q, hQ, hQk⟩ := entry_polynomial hm ha1 hb1 le_rfl x y
    rw [entry_aeval _ m (2 * m) m _ Q hQ x y hQk, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [rootPoly_eval_mem (mem_powerSet.2 ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), rfl⟩), mul_zero]
  rw [aeval_rootPoly]
  exact (((complexKernel_isUnit hab (baseOrder m)).pow m).mul_right_eq_zero).1 h1

include ha ha1 hb hb1 hab in
theorem sweep_annihilated (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m + 1))) :
    aeval (complexKernel a b σ) (rootPoly (powerSet m ((a + b - 1 : ℝ) : ℂ)) (2 * m)) = 0 := by
  obtain ⟨h, hh⟩ := exists_relabelling σ
  rw [complexKernel_reindex ha ha1 hb hb1 hh]
  have := aeval_algHom_apply (Matrix.reindexAlgEquiv ℂ ℂ h.symm).toAlgHom (complexKernel a b (baseOrder m))
    (rootPoly (powerSet m ((a + b - 1 : ℝ) : ℂ)) (2 * m))
  rw [base_annihilated ha1 hb1 hab hm, map_zero] at this
  exact this

theorem powerSet_ne_zero {c : ℂ} (hc : c ≠ 0) : ∀ v ∈ powerSet m c, v ≠ 0 := fun v hv => by
  obtain ⟨j, -, rfl⟩ := mem_powerSet.1 hv
  exact pow_ne_zero _ hc

/-- The coefficient of `κ ^ R` in (9) is not `0` for a suitable start. -/
theorem exists_linear_coeff (hm : 1 ≤ m) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h1 : a + b - 1 ≠ 1) :
    ∃ x : State (m + 1), (affineProd (fun i : Fin m => ((letterLaw a b (word x i) : ℝ) : ℂ))
      fun i => ((1 - letterLaw a b (word x i) : ℝ) : ℂ)).coeff 1 ≠ 0 := by
  classical
  have hsum := letterLaw_sum h1
  have hnn := fun w => letterLaw_nonneg ha1 hb1 w
  obtain ⟨v, hv⟩ : ∃ v, 0 < letterLaw a b v := by
    by_contra hc
    push Not at hc
    linarith [hc true, hc false]
  have hneg : 1 - letterLaw a b (!v) = letterLaw a b v := by cases v <;> simp <;> linarith
  have hle : ∀ w, 0 ≤ 1 - letterLaw a b w := fun w => by cases w <;> linarith [hnn true, hnn false]
  obtain ⟨x, hx, -⟩ := exists_section hm fun i : Fin m => if i.val = 0 then !v else v
  refine ⟨x, ?_⟩
  have hcoeff : (affineProd (fun i : Fin m => ((letterLaw a b (word x i) : ℝ) : ℂ))
      fun i => ((1 - letterLaw a b (word x i) : ℝ) : ℂ)).coeff 1 =
      ((∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, letterLaw a b (word x j)) * (1 - letterLaw a b (word x i)) : ℝ) :
        ℂ) := by
    have e1 : ∀ Q : ℂ[X], Q.coeff 1 = (derivative Q).eval 0 := fun Q => by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
    rw [e1]
    unfold affineProd
    rw [derivative_prod_finset, eval_finsetSum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [eval_prod]
  rw [hcoeff, Complex.ofReal_ne_zero]
  refine ne_of_gt (Finset.sum_pos' (fun i _ => mul_nonneg (Finset.prod_nonneg fun j _ => hnn _) (hle _))
    ⟨⟨0, hm⟩, Finset.mem_univ _, ?_⟩)
  have h0 : word x ⟨0, hm⟩ = !v := by rw [hx]; simp
  rw [h0, hneg]
  refine mul_pos (Finset.prod_pos fun j hj => ?_) hv
  have hj0 : j.val ≠ 0 := fun hc => (Finset.mem_erase.1 hj).1 (Fin.ext hc)
  have : word x j = v := by rw [hx]; exact ite_eq_right hj0
  rwa [this]

include ha1 hb1 hab in
/-- The number `κ` is an eigenvalue of `P ^ (2 m)`. -/
theorem kappa_mem_spectrum (hm : 1 ≤ m) (h0 : 0 < |a + b - 1|) (h1 : |a + b - 1| < 1) :
    ((a + b - 1 : ℝ) : ℂ) ∈ spectrum ℂ (complexKernel a b (baseOrder m) ^ (2 * m)) := by
  set c : ℂ := ((a + b - 1 : ℝ) : ℂ) with hc
  set A := complexKernel a b (baseOrder m) with hA
  have hκ1 : a + b - 1 ≠ 1 := fun hc => by rw [hc, abs_one] at h1; exact lt_irrefl _ h1
  have hcn : ‖c‖ = |a + b - 1| := by rw [hc, Complex.norm_real, Real.norm_eq_abs]
  have hinj : ∀ j, c ^ j = c → j = 1 := by
    intro j hj
    have h2 : |a + b - 1| ^ j = |a + b - 1| ^ 1 := by rw [pow_one, ← hcn, ← norm_pow, hj]
    exact pow_right_injective₀ h0 h1.ne h2
  by_contra hcon
  have hunit : IsUnit (A ^ (2 * m) - algebraMap ℂ (Matrix (State (m + 1)) (State (m + 1)) ℂ) c) := by
    have := spectrum.notMem_iff.1 hcon
    rw [← neg_sub]
    exact this.neg
  have hmem : c ∈ powerSet m c := mem_powerSet.2 ⟨1, hm, pow_one c⟩
  have hsplit : rootPoly (powerSet m c) 1 = (X - C c) * rootPoly ((powerSet m c).erase c) 1 := by
    unfold rootPoly
    rw [← Finset.mul_prod_erase _ _ hmem, pow_one]
  have h2 := base_annihilated (m := m) ha1 hb1 hab hm
  rw [aeval_rootPoly, hsplit, map_mul, map_sub, aeval_X, aeval_C] at h2
  have h3 := (hunit.mul_right_eq_zero).1 h2
  obtain ⟨x, hx⟩ := exists_linear_coeff (a := a) (b := b) hm ha1 hb1 hκ1
  have hentry : ∀ k, (A ^ (0 + 2 * m * k)) x x = (affineProd (fun i : Fin m => ((letterLaw a b (word x i) : ℝ) : ℂ))
      fun i => ((1 - letterLaw a b (word x i) : ℝ) : ℂ)).eval (c ^ k) := by
    intro k
    rw [zero_add, hA, complexKernel_pow, (kernel_pow hm a b _ x x).1 (m * k) (by rw [mul_assoc]), affineProd_eval]
    unfold wordKernel
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e1 : (m * k + i.val) / m = k := by
      rw [add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt i.isLt, zero_add]
    have e2 : cyclicIndex (m * k) i = i := Fin.ext (by
      simp only [cyclicIndex]
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt])
    rw [e1, e2, letterKernel_pow hκ1, ite_eq_left rfl, hc]
    push_cast
    ring
  have h4 := entry_aeval A 0 (2 * m) m c _ (affineProd_natDegree _ _) x x hentry
    (rootPoly ((powerSet m c).erase c) 1)
  rw [h3, pow_zero, one_mul, Matrix.zero_apply, Finset.sum_eq_single 1] at h4
  · rw [pow_one] at h4
    exact mul_ne_zero hx (rootPoly_eval_ne (Finset.notMem_erase c _)) h4.symm
  · intro j hj hj1
    rw [rootPoly_eval_mem, mul_zero]
    exact Finset.mem_erase.2 ⟨fun hc => hj1 (hinj j hc),
      mem_powerSet.2 ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), rfl⟩⟩
  · intro hj
    exact absurd (Finset.mem_range.2 (by omega)) hj

include ha ha1 hb hb1 hab in
/-- Theorem 3(i). -/
theorem diagonalizable_all_orders (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m + 1))) :
    IsDiagonalizable (complexKernel a b σ) ∧
    (∀ μ ∈ spectrum ℂ (complexKernel a b σ), ∃ j : ℕ, j ≤ m ∧ μ ^ (2 * m) = ((a + b - 1 : ℝ) : ℂ) ^ j) ∧
    (0 < |a + b - 1| → |a + b - 1| < 1 →
      IsGreatest {r : ℝ | r < 1 ∧ ∃ μ ∈ spectrum ℂ (complexKernel a b σ), ‖μ‖ = r}
        (|a + b - 1| ^ (1 / (2 * (m : ℝ))))) := by
  have hκ : ((a + b - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => hab (by linarith)
  have hann := sweep_annihilated ha ha1 hb hb1 hab hm σ
  have hroots : ∀ μ ∈ spectrum ℂ (complexKernel a b σ), ∃ j : ℕ, j ≤ m ∧ μ ^ (2 * m) = ((a + b - 1 : ℝ) : ℂ) ^ j := by
    intro μ hμ
    obtain ⟨j, hj, h⟩ := mem_powerSet.1 (pow_mem_of_rootPoly _ _ _ hann hμ)
    exact ⟨j, hj, h.symm⟩
  refine ⟨isDiagonalizable_of_rootPoly _ _ (powerSet_ne_zero hκ) (by omega) hann, hroots, fun h0 h1 => ?_⟩
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h2m : 2 * m ≠ 0 := by omega
  have hexp : (1 : ℝ) / (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
  have hnorm : ‖((a + b - 1 : ℝ) : ℂ)‖ = |a + b - 1| := by rw [Complex.norm_real, Real.norm_eq_abs]
  constructor
  · refine ⟨Real.rpow_lt_one h0.le h1 (by positivity), ?_⟩
    obtain ⟨h, hh⟩ := exists_relabelling σ
    have h2 := kappa_mem_spectrum (m := m) ha1 hb1 hab hm h0 h1
    rw [spectrum.map_pow_of_pos _ (by omega)] at h2
    obtain ⟨μ, hμ, hμκ⟩ := h2
    refine ⟨μ, ?_, ?_⟩
    · rw [complexKernel_reindex ha ha1 hb hb1 hh, AlgEquiv.spectrum_eq]
      exact hμ
    · have h3 : ‖μ‖ ^ (2 * m) = |a + b - 1| := by
        rw [← norm_pow, ← hnorm]
        exact congrArg _ hμκ
      rw [← h3, hexp, Real.pow_rpow_inv_natCast (norm_nonneg _) h2m]
  · rintro r ⟨hr, μ, hμ, rfl⟩
    obtain ⟨j, hj, hμj⟩ := hroots μ hμ
    have h3 : ‖μ‖ ^ (2 * m) = |a + b - 1| ^ j := by rw [← norm_pow, hμj, norm_pow, hnorm]
    have hj1 : 1 ≤ j := by
      by_contra hc
      have : j = 0 := by omega
      rw [this, pow_zero] at h3
      exact absurd h3 (pow_lt_one₀ (norm_nonneg _) hr h2m).ne
    have h4 : ‖μ‖ ^ (2 * m) ≤ |a + b - 1| := by
      rw [h3]
      exact (pow_le_pow_of_le_one h0.le h1.le hj1).trans_eq (pow_one _)
    rw [hexp, ← Real.pow_rpow_inv_natCast (norm_nonneg μ) h2m]
    exact Real.rpow_le_rpow (by positivity) h4 (by positivity)

end

end CutoffRuleCellularAutomatonDriven
