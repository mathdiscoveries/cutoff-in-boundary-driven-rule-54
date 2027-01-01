/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import CutoffRuleCellularAutomatonDriven.Equilibrium
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Matrices annihilated by a polynomial with distinct roots

A square complex matrix `A` with `Π (A ^ n - v) = 0`, where `v` runs through a finite set of nonzero numbers and `n ≥ 1`, is
diagonalizable, and `μ ^ n` lies in this set for each eigenvalue `μ` of `A`. The matrix of a sweep with rates `a`, `b` has
a nonzero determinant if `a + b ≠ 1`.
-/

@[expose] public section

open Polynomial

namespace CutoffRuleCellularAutomatonDriven

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isDiagonalizable_of_span (A : Matrix ι ι ℂ)
    (h : ⊤ ≤ Submodule.span ℂ {v : ι → ℂ | ∃ μ : ℂ, Matrix.mulVec A v = μ • v}) : IsDiagonalizable A := by
  classical
  let b₀ := Module.Basis.ofSpan h
  have hfin : Fintype _ := FiniteDimensional.fintypeBasisIndex b₀
  have hcard := Module.finrank_eq_card_basis b₀
  rw [Module.finrank_fintype_fun_eq_card] at hcard
  let b := b₀.reindex (Fintype.equivOfCardEq hcard.symm)
  have hb : ∀ j, ∃ μ : ℂ, Matrix.mulVec A (b j) = μ • b j := by
    intro j
    have : b j ∈ Set.range b₀ := by
      rw [Module.Basis.reindex_apply]
      exact Set.mem_range_self _
    exact Module.Basis.ofSpan_subset h this
  choose d hd using hb
  refine ⟨(Pi.basisFun ℂ ι).toMatrix b, d, ?_, ?_⟩
  · have := (Pi.basisFun ℂ ι).invertibleToMatrix b
    exact isUnit_of_invertible _
  · ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have := congrFun (hd j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [this, mul_comm]

/-- The polynomial `Π (X ^ n - v)` over the elements `v` of `V`. -/
noncomputable def rootPoly (V : Finset ℂ) (n : ℕ) : ℂ[X] := ∏ v ∈ V, (X ^ n - C v)

theorem rootPoly_separable (V : Finset ℂ) (hV : ∀ v ∈ V, v ≠ 0) {n : ℕ} (hn : 1 ≤ n) : (rootPoly V n).Separable := by
  refine separable_prod' (fun x _ y _ hxy => ?_) fun x hx => ?_
  · have h : x - y ≠ 0 := sub_ne_zero.2 hxy
    refine ⟨-C (x - y)⁻¹, C (x - y)⁻¹, ?_⟩
    have : -C (x - y)⁻¹ * (X ^ n - C x) + C (x - y)⁻¹ * (X ^ n - C y) = C (x - y)⁻¹ * C (x - y) := by
      rw [C_sub]; ring
    rw [this, ← C_mul, inv_mul_cancel₀ h, C_1]
  · exact separable_X_pow_sub_C x (Nat.cast_ne_zero.2 (by omega)) (hV x hx)

theorem aeval_rootPoly (A : Matrix ι ι ℂ) (V : Finset ℂ) (n : ℕ) :
    aeval A (rootPoly V n) = aeval (A ^ n) (rootPoly V 1) := by
  have h : rootPoly V n = (rootPoly V 1).comp (X ^ n) := by
    unfold rootPoly
    rw [prod_comp]
    simp only [sub_comp, pow_one, X_comp, C_comp]
  rw [h, aeval_comp, map_pow, aeval_X]

theorem isDiagonalizable_of_rootPoly (A : Matrix ι ι ℂ) (V : Finset ℂ) (hV : ∀ v ∈ V, v ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (h : aeval A (rootPoly V n) = 0) : IsDiagonalizable A := by
  have h1 : aeval (Matrix.toLin' A) (rootPoly V n) = 0 := by
    have := aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := ι)).toAlgHom A (rootPoly V n)
    rw [h, map_zero] at this
    exact this
  have h2 := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (rootPoly_separable V hV hn).squarefree
    h1).iSup_eigenspace_eq_top
  refine isDiagonalizable_of_span A ?_
  rw [← h2]
  refine iSup_le fun μ v hv => Submodule.subset_span ⟨μ, ?_⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
  exact hv

theorem pow_mem_of_rootPoly [Nonempty ι] (A : Matrix ι ι ℂ) (V : Finset ℂ) (n : ℕ)
    (h : aeval A (rootPoly V n) = 0) {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) : μ ^ n ∈ V := by
  have h1 := spectrum.subset_polynomial_aeval A (rootPoly V n) ⟨μ, hμ, rfl⟩
  rw [h, spectrum.zero_eq, Set.mem_singleton_iff] at h1
  unfold rootPoly at h1
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_C] at h1
  obtain ⟨v, hv, h2⟩ := Finset.prod_eq_zero_iff.1 h1
  rwa [sub_eq_zero.1 h2]

/-- If the entry of `A ^ (s + n k)` at `(x, y)` is the value at `c ^ k` of a polynomial of degree at most `d`, for all `k`,
then the entry of `A ^ s g(A ^ n)` is a combination of the values of `g` at the powers of `c`. -/
theorem entry_aeval (A : Matrix ι ι ℂ) (s n d : ℕ) (c : ℂ) (Q : ℂ[X]) (hQ : Q.natDegree ≤ d) (x y : ι)
    (h : ∀ k, (A ^ (s + n * k)) x y = Q.eval (c ^ k)) (g : ℂ[X]) :
    (A ^ s * aeval (A ^ n) g) x y = ∑ j ∈ Finset.range (d + 1), Q.coeff j * g.eval (c ^ j) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, Matrix.add_apply, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [eval_add]; ring
  | monomial k r =>
    rw [aeval_monomial, ← pow_mul, ← mul_assoc, ← Algebra.commutes, mul_assoc, ← pow_add, ← Algebra.smul_def,
      Matrix.smul_apply, h, eval_eq_sum_range' (Nat.lt_succ_of_le hQ), smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_monomial, ← pow_mul, ← pow_mul, mul_comm j k]
    ring

end

/-! ## The determinant of a sweep -/

theorem siteKernel_det_ne_zero {n : ℕ} {a b : ℝ} (hab : a + b ≠ 1) (i : Fin n) : (siteKernel a b i).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine hv (funext fun x => ?_)
  have key : ∀ x, flipRate a b x i * v (flipCell i x) + (1 - flipRate a b x i) * v x = 0 := by
    intro x
    have h1 := congrFun h0 x
    have h2 := siteKernel_mul a b i (Matrix.of fun x (_ : State n) => v x) x x
    rw [Matrix.mul_apply] at h2
    exact h2.symm.trans h1
  have h1 := key x
  have h2 := key (flipCell i x)
  have e1 : flipCell i (flipCell i x) = x := by
    funext j
    unfold flipCell
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [e1] at h2
  have hr : rightNbr (flipCell i x) i = rightNbr x i := by
    unfold rightNbr
    split_ifs with h3
    · exact Function.update_of_ne (fun hc => by have := congrArg Fin.val hc; simp at this) _ _
    · rfl
  have hl : i.val ≠ 0 → leftNbr false (flipCell i x) i = leftNbr false x i := by
    intro h3
    unfold leftNbr
    rw [ite_eq_right h3, ite_eq_right h3]
    exact Function.update_of_ne (fun hc => by have := congrArg Fin.val hc; simp only at this; omega) _ _
  have hx : flipCell i x i = !x i := Function.update_self _ _ _
  have hd : 1 - flipRate a b x i - flipRate a b (flipCell i x) i ≠ 0 := by
    unfold flipRate
    rw [hr, hx]
    by_cases h3 : i.val = 0
    · rw [ite_eq_left h3, ite_eq_left h3]
      cases rightNbr x i <;> cases x i <;> simp
      · exact fun hc => hab (by linarith)
      · exact fun hc => hab (by linarith)
    · rw [ite_eq_right h3, ite_eq_right h3, hl h3]
      cases (leftNbr false x i || rightNbr x i) <;> simp
  have h4 : (1 - flipRate a b x i - flipRate a b (flipCell i x) i) * v x = 0 := by
    linear_combination (1 - flipRate a b (flipCell i x) i) * h1 - flipRate a b x i * h2
  exact (mul_eq_zero.1 h4).resolve_left hd

/-- The matrix `P` is invertible when `a + b ≠ 1`. -/
theorem rateKernel_det_ne_zero {n : ℕ} {a b : ℝ} (hab : a + b ≠ 1) (σ : Equiv.Perm (Fin n)) :
    (rateKernel a b σ).det ≠ 0 := by
  unfold rateKernel
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.det_mul]
    exact mul_ne_zero (siteKernel_det_ne_zero hab _) ih

theorem complexKernel_eq {n : ℕ} (a b : ℝ) (σ : Equiv.Perm (Fin n)) :
    complexKernel a b σ = (Complex.ofRealHom.mapMatrix) (rateKernel a b σ) := rfl

theorem complexKernel_pow {n : ℕ} (a b : ℝ) (σ : Equiv.Perm (Fin n)) (t : ℕ) (x y : State n) :
    (complexKernel a b σ ^ t) x y = (((rateKernel a b σ ^ t) x y : ℝ) : ℂ) := by
  rw [complexKernel_eq, ← map_pow]
  rfl

theorem complexKernel_isUnit {n : ℕ} {a b : ℝ} (hab : a + b ≠ 1) (σ : Equiv.Perm (Fin n)) :
    IsUnit (complexKernel a b σ) := by
  rw [Matrix.isUnit_iff_isUnit_det, complexKernel_eq, ← RingHom.map_det]
  exact isUnit_iff_ne_zero.2 (Complex.ofReal_ne_zero.2 (rateKernel_det_ne_zero hab σ))

end CutoffRuleCellularAutomatonDriven
