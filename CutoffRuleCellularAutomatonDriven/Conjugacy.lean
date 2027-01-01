/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CutoffRuleCellularAutomatonDriven.Steps
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Range

/-!
# All update orders are relabellings of one another

`SameUpTo l l'` says that one bijection of the states turns the product of the updates in the list `l` into that in the
list `l'`, for all real rates at once. A block of updates that leaves out the first cell can be moved from the front of a
list to its end in this way. So every order of all cells is related to the order `n, n - 1, …, 1`, and any two
orders are related to each other.
-/

@[expose] public section

namespace CutoffRuleCellularAutomatonDriven

variable {n : ℕ}

/-- One bijection `h` of the states turns the product of the updates in `l` into the product of those in `l'`, for all real
rates `a` and `b`. -/
def SameUpTo (l l' : List (Fin n)) : Prop :=
  ∃ h : Equiv.Perm (State n), ∀ (a b : ℝ) (x y : State n), listKernel a b l x y = listKernel a b l' (h x) (h y)

theorem SameUpTo.symm {l l' : List (Fin n)} (h : SameUpTo l l') : SameUpTo l' l := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g.symm, fun a b x y => by rw [hg]; simp⟩

theorem SameUpTo.trans {l l' l'' : List (Fin n)} (h : SameUpTo l l') (h' : SameUpTo l' l'') : SameUpTo l l'' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact ⟨g.trans g', fun a b x y => by rw [hg, hg']; rfl⟩

theorem SameUpTo.of_eq {l l' : List (Fin n)} (h : ∀ a b : ℝ, listKernel a b l = listKernel a b l') : SameUpTo l l' :=
  ⟨Equiv.refl _, fun a b x y => by rw [h]; rfl⟩

/-- The passage from `HK` to `KH` in Lemma 1. -/
theorem SameUpTo.rotate (l l' : List (Fin n)) (hl : ∀ i ∈ l, i.val ≠ 0) : SameUpTo (l ++ l') (l' ++ l) := by
  refine ⟨Equiv.ofBijective _ (listSweep_bijective false l), fun a b x y => ?_⟩
  have h1 : ∀ (B : Matrix (State n) (State n) ℝ) (z w : State n),
      (listKernel a b l * B) z w = B (listSweep false l z) w := by
    intro B z w
    simp only [Matrix.mul_apply, listKernel_of_ne a b false l hl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have h2 : ∀ (B : Matrix (State n) (State n) ℝ) (z w : State n),
      (B * listKernel a b l) z (listSweep false l w) = B z w := by
    intro B z w
    simp only [Matrix.mul_apply, listKernel_of_ne a b false l hl, mul_ite, mul_one, mul_zero,
      (listSweep_bijective false l).injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [listKernel_append, listKernel_append, h1]
  exact (h2 _ _ _).symm

theorem listKernel_commute_of (a b : ℝ) (i : Fin n) (l : List (Fin n))
    (hl : ∀ j ∈ l, i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) :
    Commute (siteKernel a b i) (listKernel a b l) := by
  induction l with
  | nil => simp [listKernel]
  | cons j l ih =>
    rw [listKernel_cons]
    obtain ⟨h, h1, h2⟩ := hl j (by simp)
    exact (siteKernel_commute a b h h1 h2).mul_right (ih fun k hk => hl k (by simp [hk]))

/-- The cells `k - 1, …, 1, 0` in this order. -/
def downTo (k : ℕ) (hk : k ≤ n) : List (Fin n) :=
  ((List.finRange k).map (Fin.castLE hk)).reverse

theorem downTo_succ (k : ℕ) (hk : k + 1 ≤ n) :
    downTo (k + 1) hk = ⟨k, hk⟩ :: downTo k (Nat.le_of_succ_le hk) := by
  unfold downTo
  rw [List.finRange_succ_last]
  simp [Function.comp_def, Fin.castLE]

theorem mem_downTo {k : ℕ} {hk : k ≤ n} {i : Fin n} (h : i ∈ downTo k hk) : i.val < k := by
  unfold downTo at h
  simp only [List.mem_reverse, List.mem_map] at h
  obtain ⟨j, -, rfl⟩ := h
  exact j.isLt

/-- The iteration in the proof of Lemma 1, one cell at a time: `l` holds the cells from `k` on, in any order. -/
theorem sameUpTo_downTo (d k : ℕ) (hk : k ≤ n) (hd : n - k = d) (l : List (Fin n)) (hnd : l.Nodup)
    (hl : ∀ i : Fin n, i ∈ l ↔ k ≤ i.val) : SameUpTo (l ++ downTo k hk) (downTo n le_rfl) := by
  induction d generalizing k l with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    have : l = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => by have := (hl i).1 hi; omega
    subst this
    exact .of_eq fun _ _ => rfl
  | succ d ih =>
    have hkn : k + 1 ≤ n := by omega
    obtain ⟨A, B, rfl⟩ := List.append_of_mem ((hl ⟨k, hkn⟩).2 le_rfl)
    have hnd' : (A ++ B).Nodup ∧ (⟨k, hkn⟩ : Fin n) ∉ A ++ B := by
      have := List.nodup_middle.1 hnd
      exact ⟨(List.nodup_cons.1 this).2, (List.nodup_cons.1 this).1⟩
    have hAB : ∀ i : Fin n, i ∈ A ++ B ↔ k + 1 ≤ i.val := by
      intro i
      have h1 := hl i
      constructor
      · intro hi
        have h2 : k ≤ i.val := h1.1 (by simp only [List.mem_append, List.mem_cons] at hi ⊢; tauto)
        have h3 : i.val ≠ k := fun hc => hnd'.2 (by rwa [show (⟨k, hkn⟩ : Fin n) = i from Fin.ext hc.symm])
        omega
      · intro hi
        have h2 := h1.2 (by omega)
        simp only [List.mem_append, List.mem_cons] at h2 ⊢
        rcases h2 with h2 | h2 | h2
        · exact Or.inl h2
        · rw [h2] at hi; simp at hi
        · exact Or.inr h2
    have key := ih (k + 1) hkn (by omega) (A ++ B) hnd'.1 hAB
    rw [downTo_succ] at key
    -- cells other than `k + 1` in the rest of the list commute with cell `k`
    have hcomm : ∀ C : List (Fin n), (∀ i ∈ C, k + 1 ≤ i.val ∧ i.val ≠ k + 1) →
        ∀ a b, Commute (siteKernel a b ⟨k, hkn⟩) (listKernel a b C) := by
      intro C hC a b
      refine listKernel_commute_of a b _ C fun j hj => ?_
      have := hC j hj
      refine ⟨fun hc => ?_, ?_, ?_⟩
      · rw [← hc] at this; simp at this
      · exact Ne.symm this.2
      · simp only; omega
    by_cases hB : ∃ i ∈ B, i.val = k + 1
    · -- the cell `k + 1` comes later: move cell `k` to the front, then rotate the rest to the end and back
      obtain ⟨i, hiB, hi⟩ := hB
      have hA : ∀ j ∈ A, k + 1 ≤ j.val ∧ j.val ≠ k + 1 := by
        intro j hj
        refine ⟨(hAB j).1 (by simp [hj]), fun hc => ?_⟩
        have hij : j = i := Fin.ext (hc.trans hi.symm)
        subst hij
        exact (List.nodup_append.1 hnd'.1).2.2 j hj j hiB rfl
      have hdown : ∀ (a b : ℝ), Commute (listKernel a b (A ++ B)) (listKernel a b (downTo k hk)) := by
        intro a b
        have : ∀ C : List (Fin n), (∀ j ∈ C, k + 1 ≤ j.val) →
            Commute (listKernel a b C) (listKernel a b (downTo k hk)) := by
          intro C
          induction C with
          | nil => intro _; simp [listKernel]
          | cons j C ihC =>
            intro hC
            rw [listKernel_cons]
            refine Commute.mul_left (listKernel_commute_of a b j _ fun i hi => ?_)
              (ihC fun i hi => hC i (by simp [hi]))
            have h1 := mem_downTo hi
            have h2 := hC j (by simp)
            refine ⟨fun hc => ?_, ?_, ?_⟩
            · rw [hc] at h2; omega
            · omega
            · omega
        exact this _ fun j hj => (hAB j).1 hj
      have step1 : SameUpTo (A ++ ⟨k, hkn⟩ :: B ++ downTo k hk)
          ((⟨k, hkn⟩ :: downTo k hk) ++ (A ++ B)) := by
        refine .of_eq fun a b => ?_
        rw [show A ++ ⟨k, hkn⟩ :: B ++ downTo k hk = (A ++ (⟨k, hkn⟩ :: B)) ++ downTo k hk from rfl]
        rw [listKernel_append, listKernel_append, listKernel_cons, listKernel_append a b (_ :: _), listKernel_cons,
          ← mul_assoc, ← (hcomm A hA a b).eq, mul_assoc, mul_assoc, ← mul_assoc (listKernel a b A),
          ← listKernel_append, (hdown a b).eq, mul_assoc]
      refine step1.trans (SameUpTo.trans ?_ key)
      exact (SameUpTo.rotate (A ++ B) _ fun j hj => by have := (hAB j).1 hj; omega).symm
    · -- the cell `k + 1` does not come later: move cell `k` to the end
      have hB' : ∀ j ∈ B, k + 1 ≤ j.val ∧ j.val ≠ k + 1 := fun j hj =>
        ⟨(hAB j).1 (by simp [hj]), fun hc => hB ⟨j, hj, hc⟩⟩
      refine SameUpTo.trans (.of_eq fun a b => ?_) key
      rw [show A ++ ⟨k, hkn⟩ :: B ++ downTo k hk = (A ++ (⟨k, hkn⟩ :: B)) ++ downTo k hk from rfl]
      rw [listKernel_append, listKernel_append, listKernel_cons, listKernel_append, listKernel_append, listKernel_cons,
        (hcomm B hB' a b).eq]
      simp only [mul_assoc]

theorem sameUpTo_of_perm (σ τ : Equiv.Perm (Fin n)) :
    SameUpTo ((List.finRange n).map σ) ((List.finRange n).map τ) := by
  have key : ∀ σ : Equiv.Perm (Fin n), SameUpTo ((List.finRange n).map σ) (downTo n le_rfl) := by
    intro σ
    have := sameUpTo_downTo n 0 (Nat.zero_le n) (by omega) ((List.finRange n).map σ)
      ((List.nodup_finRange n).map σ.injective) fun i => by
        simp only [zero_le, iff_true]
        exact List.mem_map.2 ⟨σ.symm i, List.mem_finRange _, by simp⟩
    simpa [downTo] using this
  exact (key σ).trans (key τ).symm

theorem exists_relabelling {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    ∃ h : Equiv.Perm (State (m + 1)), IsRelabelling σ h := by
  obtain ⟨h, hh⟩ := sameUpTo_of_perm σ (baseOrder m)
  exact ⟨h, fun a b _ _ _ _ x y => by rw [rateKernel_eq_listKernel, rateKernel_eq_listKernel, hh]⟩

theorem rateKernel_pow_relabel {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} {h : Equiv.Perm (State (m + 1))}
    (hh : IsRelabelling σ h) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (t : ℕ)
    (x y : State (m + 1)) :
    (rateKernel a b σ ^ t) x y = (rateKernel a b (baseOrder m) ^ t) (h x) (h y) := by
  induction t generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp h fun z => rateKernel a b (baseOrder m) (h x) z * (rateKernel a b (baseOrder m) ^ t) z (h y)]
    exact Finset.sum_congr rfl fun z _ => by rw [hh a b ha ha1 hb hb1, ih]

end CutoffRuleCellularAutomatonDriven
